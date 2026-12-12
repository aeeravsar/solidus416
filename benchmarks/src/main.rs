use std::env;
use std::fs::File;
use std::hint::black_box;
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant};

const BATCH: usize = 32;
const MESSAGE: &[u8; 64] = b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const SUITES: [&str; 9] = [
    "solidus416",
    "solidus416-ifma",
    "solidus416-asm",
    "liquidus416",
    "p384",
    "p521",
    "aws-lc",
    "ed448-goldilocks",
    "dalek",
];
const USAGE: &str = "Usage: ecc-benchmarks [--suite all|solidus416|solidus416-ifma|solidus416-asm|liquidus416|p384|p521|aws-lc|ed448-goldilocks|dalek] \
    [--samples N] [--sample-ms M] [--warmup-ms W] [--backend-label LABEL] [--json-out PATH]";

struct Options {
    suite: String,
    samples: usize,
    sample_ms: u64,
    warmup_ms: u64,
    backend_label: Option<String>,
    json_out: Option<PathBuf>,
}

impl Options {
    fn parse() -> Result<Option<Self>, String> {
        let mut options = Self {
            suite: "all".into(),
            samples: 31,
            sample_ms: 15,
            warmup_ms: 600,
            backend_label: None,
            json_out: None,
        };
        let mut args = env::args().skip(1);
        while let Some(arg) = args.next() {
            if arg == "--help" || arg == "-h" {
                return Ok(None);
            }
            let value = args
                .next()
                .ok_or_else(|| format!("Missing value for {arg}"))?;
            let invalid = || format!("Invalid value for {arg}: {value}");
            match arg.as_str() {
                "--suite" if value == "all" || SUITES.contains(&value.as_str()) => {
                    options.suite = value;
                }
                "--samples" => {
                    options.samples = value.parse().map_err(|_| invalid())?;
                    if options.samples == 0 {
                        return Err(invalid());
                    }
                }
                "--sample-ms" => {
                    options.sample_ms = value.parse().map_err(|_| invalid())?;
                    if options.sample_ms == 0 {
                        return Err(invalid());
                    }
                }
                "--warmup-ms" => options.warmup_ms = value.parse().map_err(|_| invalid())?,
                "--backend-label" if !value.is_empty() => options.backend_label = Some(value),
                "--json-out" if !value.is_empty() => options.json_out = Some(value.into()),
                _ => return Err(invalid()),
            }
        }
        Ok(Some(options))
    }
}

enum Counter {
    #[cfg(target_os = "linux")]
    Perf(File),
    #[cfg(target_arch = "x86_64")]
    Tsc,
    None,
}

impl Counter {
    fn open() -> (Self, Option<io::Error>) {
        #[cfg(target_os = "linux")]
        let error = match Self::open_perf() {
            Ok(file) => return (Self::Perf(file), None),
            Err(error) => Some(error),
        };
        #[cfg(not(target_os = "linux"))]
        let error = None;
        #[cfg(target_arch = "x86_64")]
        {
            use std::arch::x86_64::__cpuid;
            // SAFETY: CPUID is available on x86-64. Older compilers mark it unsafe.
            #[allow(unused_unsafe)]
            let has_rdtscp = unsafe {
                __cpuid(0x8000_0000).eax >= 0x8000_0001 && __cpuid(0x8000_0001).edx & (1 << 27) != 0
            };
            if has_rdtscp {
                return (Self::Tsc, error);
            }
        }
        (Self::None, error)
    }

    #[cfg(target_os = "linux")]
    fn open_perf() -> io::Result<File> {
        use std::os::fd::FromRawFd;

        // Linux perf_event_attr VER0 layout. The flags form a native C bitfield.
        #[repr(C)]
        struct Attr {
            event_type: u32,
            size: u32,
            config: u64,
            sample_period: u64,
            sample_type: u64,
            read_format: u64,
            flags: u64,
            wakeup_events: u32,
            bp_type: u32,
            bp_addr: u64,
        }
        let flags = (1u64 << 2) | (1 << 5) | (1 << 6); // pinned, exclude kernel/hypervisor
        let attr = Attr {
            event_type: 0, // PERF_TYPE_HARDWARE
            size: 64,      // PERF_ATTR_SIZE_VER0
            config: 0,     // PERF_COUNT_HW_CPU_CYCLES
            sample_period: 0,
            sample_type: 0,
            read_format: 0,
            flags: if cfg!(target_endian = "big") {
                flags.reverse_bits()
            } else {
                flags
            },
            wakeup_events: 0,
            bp_type: 0,
            bp_addr: 0,
        };

        // SAFETY: attr has the kernel ABI layout and lives through the syscall.
        // pid=0 and cpu=-1 count the calling thread on whichever CPU it runs.
        let fd = unsafe {
            libc::syscall(
                libc::SYS_perf_event_open,
                &raw const attr,
                0i32,
                -1i32,
                -1i32,
                (1 as libc::c_ulong) << 3, // PERF_FLAG_FD_CLOEXEC
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: a successful syscall returns a new owned descriptor.
        let file = unsafe { File::from_raw_fd(fd as i32) };
        let start = Self::read_perf(&file)?;
        black_box(spin(1));
        if Self::read_perf(&file)? <= start {
            return Err(io::Error::other("hardware cycle counter did not advance"));
        }
        Ok(file)
    }

    #[cfg(target_os = "linux")]
    fn read_perf(file: &File) -> io::Result<u64> {
        use std::io::Read;
        let mut bytes = [0; 8];
        (&*file).read_exact(&mut bytes)?;
        Ok(u64::from_ne_bytes(bytes))
    }

    fn label(&self) -> &'static str {
        match self {
            #[cfg(target_os = "linux")]
            Self::Perf(_) => "perf_hw_cpu_cycles",
            #[cfg(target_arch = "x86_64")]
            Self::Tsc => "rdtsc_ref_ticks",
            Self::None => "none",
        }
    }

    fn read(&self, _start: bool) -> u64 {
        match self {
            #[cfg(target_os = "linux")]
            Self::Perf(file) => {
                Self::read_perf(file).expect("could not read hardware cycle counter")
            }
            #[cfg(target_arch = "x86_64")]
            Self::Tsc => {
                let hi: u32;
                let lo: u32;
                // SAFETY: x86-64 supports LFENCE and RDTSC. open() tests RDTSCP.
                // The asm has a compiler memory barrier on both sample boundaries.
                unsafe {
                    if _start {
                        std::arch::asm!(
                            "lfence", "rdtsc", "lfence",
                            out("eax") lo, out("edx") hi, options(nostack, preserves_flags)
                        );
                    } else {
                        std::arch::asm!(
                            "rdtscp", "lfence",
                            out("eax") lo, out("edx") hi, out("ecx") _,
                            options(nostack, preserves_flags)
                        );
                    }
                }
                (u64::from(hi) << 32) | u64::from(lo)
            }
            Self::None => 0,
        }
    }
}

fn warmup(duration: Duration) {
    let start = Instant::now();
    let mut value = 1u64;
    while start.elapsed() < duration {
        value = spin(value);
    }
}

fn spin(mut value: u64) -> u64 {
    for _ in 0..1024 {
        value = black_box(value.wrapping_mul(6364136223846793005).wrapping_add(1));
    }
    value
}

struct Stats {
    min: f64,
    q1: f64,
    median: f64,
    q3: f64,
    max: f64,
}

impl Stats {
    fn from_samples(values: &mut [f64]) -> Self {
        values.sort_unstable_by(f64::total_cmp);
        let quantile = |quartile: usize| {
            let rank = (values.len() - 1) * quartile;
            let lower = rank / 4;
            let upper = (lower + 1).min(values.len() - 1);
            values[lower] + (values[upper] - values[lower]) * (rank % 4) as f64 / 4.0
        };
        Self {
            min: values[0],
            q1: quantile(1),
            median: quantile(2),
            q3: quantile(3),
            max: values[values.len() - 1],
        }
    }

    fn json(&self, out: &mut dyn Write) -> io::Result<()> {
        write!(
            out,
            r#"{{"min":{:.6},"q1":{:.6},"median":{:.6},"q3":{:.6},"iqr":{:.6},"max":{:.6}}}"#,
            self.min,
            self.q1,
            self.median,
            self.q3,
            self.q3 - self.q1,
            self.max
        )
    }
}

struct Row {
    suite: &'static str,
    op: &'static str,
    batch_size: usize,
    note: &'static str,
    iters: u64,
    ns: Stats,
    cycles: Option<Stats>,
}

struct Bench {
    options: Options,
    counter: Counter,
    perf_error: Option<io::Error>,
    suite: &'static str,
    rows: Vec<Row>,
}

impl Bench {
    fn measure<T>(
        &mut self,
        op: &'static str,
        batch_size: usize,
        note: &'static str,
        mut operation: impl FnMut() -> T,
    ) {
        let mut sample = |iters| {
            let start = Instant::now();
            let first = self.counter.read(true);
            for _ in 0..iters {
                let _ = black_box(operation());
            }
            let last = self.counter.read(false);
            (start.elapsed(), last.wrapping_sub(first))
        };
        let target = Duration::from_millis(self.options.sample_ms);
        let mut iters = 1u64;
        let mut ns = vec![0.0; self.options.samples];
        let mut cycles = vec![0.0; self.options.samples];
        loop {
            if sample(iters).0 >= target {
                let units = iters as f64 * batch_size as f64;
                let full_series = ns.iter_mut().zip(&mut cycles).all(|(ns, cycles)| {
                    let (elapsed, ticks) = sample(iters);
                    *ns = elapsed.as_secs_f64() * 1e9 / units;
                    *cycles = ticks as f64 / units;
                    elapsed >= target
                });
                if full_series {
                    break;
                }
            }
            iters = iters
                .checked_mul(2)
                .expect("calibration iteration overflow");
        }
        self.rows.push(Row {
            suite: self.suite,
            op,
            batch_size,
            note,
            iters,
            ns: Stats::from_samples(&mut ns),
            cycles: (!matches!(self.counter, Counter::None))
                .then(|| Stats::from_samples(&mut cycles)),
        });
    }

    fn json(&self, out: &mut dyn Write) -> io::Result<()> {
        let counter = self.counter.label();
        write!(
            out,
            r#"{{"samples":{},"sample_ms":{},"warmup_ms":{},"cycle_counter":"{counter}","perf_error":"#,
            self.options.samples, self.options.sample_ms, self.options.warmup_ms,
        )?;
        if let Some(error) = &self.perf_error {
            json_string(out, &error.to_string())?;
        } else {
            write!(out, "null")?;
        }
        writeln!(out, r#","rows":["#)?;
        for (index, row) in self.rows.iter().enumerate() {
            if index != 0 {
                writeln!(out, ",")?;
            }
            let dalek = row.suite == "dalek";
            let ifma = row.suite == "solidus416-ifma";
            let solidus_ifma = row.suite == "solidus416"
                && cfg!(feature = "solidus-ifma")
                && solidus416_ifma::has_hardware_ifma();
            let solidus_asm = row.suite == "solidus416" && !solidus_ifma && has_hardware_asm();
            let asm = row.suite == "solidus416-asm" || solidus_asm;
            let aws_lc = row.suite == "aws-lc";
            let simd_build =
                dalek && cfg!(target_arch = "x86_64") && !cfg!(curve25519_dalek_backend = "serial");
            let tier = if aws_lc {
                "native_c_asm"
            } else if ifma || solidus_ifma {
                "verified_ifma_rust"
            } else if asm {
                "scalar_asm_rust"
            } else if simd_build {
                "simd_rust"
            } else {
                "portable_rust"
            };
            write!(
                out,
                r#"{{"suite":"{}","op":"{}","tier":"{tier}","unsafe_code":{},"self_test":"passed","cycle_counter":"{counter}","batch_size":{},"iters_per_sample":{}"#,
                row.suite,
                row.op,
                aws_lc || simd_build || ifma || solidus_ifma || asm,
                row.batch_size,
                row.iters,
            )?;
            if ifma || solidus_ifma {
                write!(
                    out,
                    r#","unsafe_scope":"AVX-512 layout conversions and target-feature calls","hardware_ifma":{}"#,
                    solidus416_ifma::has_hardware_ifma(),
                )?;
            }
            if asm {
                write!(
                    out,
                    r#","unsafe_scope":"BMI2+ADX+AVX2 assembly and target-feature calls","hardware_asm":{}"#,
                    has_hardware_asm(),
                )?;
            }
            if row.suite == "solidus416" {
                write!(out, r#","backend_label":"#)?;
                json_string(
                    out,
                    if solidus_ifma {
                        self.options
                            .backend_label
                            .as_deref()
                            .unwrap_or("ifma_dispatch")
                    } else if solidus_asm {
                        self.options
                            .backend_label
                            .as_deref()
                            .unwrap_or("asm_dispatch")
                    } else {
                        "scalar"
                    },
                )?;
            }
            if dalek {
                write!(out, r#","backend_label":"#)?;
                json_string(
                    out,
                    self.options
                        .backend_label
                        .as_deref()
                        .unwrap_or(if simd_build { "auto_simd" } else { "serial" }),
                )?;
                write!(
                    out,
                    r#","backend_dispatch":"{}""#,
                    if simd_build {
                        dalek_dispatch()
                    } else {
                        "serial"
                    }
                )?;
            }
            if !row.note.is_empty() {
                write!(out, r#","note":"#)?;
                json_string(out, row.note)?;
            }
            write!(out, r#","ns":"#)?;
            row.ns.json(out)?;
            write!(out, r#","cycles":"#)?;
            if let Some(cycles) = &row.cycles {
                cycles.json(out)?;
            } else {
                write!(out, "null")?;
            }
            write!(out, "}}")?;
        }
        writeln!(out, "\n]}}")
    }
}

fn dalek_dispatch() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    {
        // dalek 5.1 enables its IFMA backend if both features are compile targets.
        if cfg!(all(
            target_feature = "avx512ifma",
            target_feature = "avx512vl"
        )) && std::arch::is_x86_feature_detected!("avx512ifma")
            && std::arch::is_x86_feature_detected!("avx512vl")
        {
            return "avx512ifma";
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            return "avx2";
        }
    }
    "serial"
}

fn json_string(out: &mut dyn Write, value: &str) -> io::Result<()> {
    write!(out, "\"")?;
    for c in value.chars() {
        match c {
            '"' => write!(out, "\\\"")?,
            '\\' => write!(out, "\\\\")?,
            '\0'..='\u{1f}' => write!(out, "\\u{:04x}", u32::from(c))?,
            _ => write!(out, "{c}")?,
        }
    }
    write!(out, "\"")
}

fn has_hardware_asm() -> bool {
    #[cfg(feature = "solidus-asm")]
    {
        solidus416_asm::has_hardware_asm()
    }
    #[cfg(not(feature = "solidus-asm"))]
    {
        false
    }
}

fn run(options: Options) -> io::Result<()> {
    let (counter, perf_error) = Counter::open();
    warmup(Duration::from_millis(options.warmup_ms));
    let mut bench = Bench {
        options,
        counter,
        perf_error,
        suite: "",
        rows: Vec::new(),
    };
    for suite in SUITES {
        if bench.options.suite != suite
            && (bench.options.suite != "all"
                || matches!(suite, "solidus416-ifma" | "solidus416-asm"))
        {
            continue;
        }
        bench.suite = suite;
        match suite {
            "solidus416" => solidus(&mut bench),
            "solidus416-ifma" => solidus_ifma(&mut bench),
            "solidus416-asm" => solidus_asm(&mut bench)?,
            "liquidus416" => liquidus(&mut bench),
            "p384" => p384(&mut bench),
            "p521" => p521(&mut bench),
            "aws-lc" => aws_lc(&mut bench),
            "ed448-goldilocks" => goldilocks(&mut bench),
            "dalek" => dalek(&mut bench),
            _ => unreachable!(),
        }
    }
    let mut out: Box<dyn Write> = match &bench.options.json_out {
        Some(path) => Box::new(BufWriter::new(File::create(path)?)),
        None => Box::new(io::stdout().lock()),
    };
    bench.json(&mut out)?;
    out.flush()
}

fn main() -> ExitCode {
    match Options::parse() {
        Ok(Some(options)) => match run(options) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("Benchmark failed: {error}");
                ExitCode::FAILURE
            }
        },
        Ok(None) => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn hex<const N: usize>(s: &str) -> [u8; N] {
    assert_eq!(s.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

macro_rules! field_benches {
    ($bench:expr, $field:ty) => {{
        let a = <$field>::from_bytes_mod_p(&[0x37; 52]);
        let b = <$field>::from_bytes_mod_p(&[0x69; 52]);
        assert_eq!(a.mul(&b), b.mul(&a));
        assert_eq!(a.square(), a.mul(&a));
        assert_eq!(a.mul(&a.invert()), <$field>::ONE);
        $bench.measure("field_mul", 1, "", || black_box(&a).mul(black_box(&b)));
        $bench.measure("field_square", 1, "", || black_box(&a).square());
        $bench.measure("field_invert", 1, "", || black_box(&a).invert());
    }};
}

fn solidus(bench: &mut Bench) {
    use solidus416::montgomery::ell2_encode_stealth;
    use solidus416::{FieldElement, MontgomeryPoint, Scalar, SolidusPoint, sig};
    use solidus416::{diffie_hellman, ell2_decode, x416_base};

    field_benches!(bench, FieldElement);

    // Successful coset-zero case from spec/solidus416_test_vectors.json.
    let secret = hex(
        "0b6b06e6d847d1667afa9e9b15fa51349595862406b370916bf558e4e6432bcbe349de92b21c2641e2966843372fb3fa54ebb598",
    );
    let peer_secret = hex(
        "b7a514d94ba5e7cd2c509039e7dfef9604e10795a7c2c5c5756b0a4999e3d136861fe531ee5419953c1106bebade487a09263f6c",
    );
    let public = MontgomeryPoint(x416_base(&secret));
    let peer = MontgomeryPoint(x416_base(&peer_secret));
    let representative = ell2_encode_stealth(&secret, 0).unwrap();
    assert_eq!(
        representative,
        hex(
            "7a6614e7663305f7e316d61c9706a1af6e526cd0ca8ec0000ddf9aeeeb5e390f4ca90aa306c629c48efd3ef85c0ca552a21908aa"
        )
    );
    assert_eq!(ell2_decode(&representative), public);
    let shared = diffie_hellman(&secret, &peer).unwrap().to_bytes();
    assert_eq!(
        shared,
        diffie_hellman(&peer_secret, &public).unwrap().to_bytes()
    );
    assert_eq!(
        shared,
        hex(
            "245b2242b141c21c6aa76a8b10a7a6f5755f842b48daf0edfe4383923b481bbbf0255d31186f993aaa13e02a4d516ed94b8eaf58"
        )
    );
    bench.measure(
        "x416_keygen",
        1,
        "Precomputed Solidus416 comb and Montgomery conversion",
        || x416_base(black_box(&secret)),
    );
    bench.measure("x416_dh", 1, "", || {
        diffie_hellman(black_box(&secret), black_box(&peer))
    });
    bench.measure(
        "ell2_encode_stealth",
        1,
        "Valid hit; excludes candidate search",
        || ell2_encode_stealth(black_box(&secret), black_box(0)),
    );
    bench.measure("ell2_decode", 1, "", || {
        ell2_decode(black_box(&representative))
    });

    let scalar = Scalar::from_bytes_mod_order(&[0x3b; 52]);
    let point = SolidusPoint::mul_base(&scalar);
    let compressed = point.compress();
    assert_eq!(point, SolidusPoint::GENERATOR.mul_scalar(&scalar));
    assert_eq!(
        point.mul_scalar(&scalar),
        SolidusPoint::mul_base(&(scalar * scalar))
    );
    assert_eq!(compressed.decompress().unwrap(), point);
    bench.measure("group_mul_base", 1, "", || {
        SolidusPoint::mul_base(black_box(&scalar))
    });
    bench.measure("group_mul_scalar", 1, "", || {
        black_box(&point).mul_scalar(black_box(&scalar))
    });
    bench.measure("group_compress", 1, "", || black_box(&point).compress());
    bench.measure("group_decompress", 1, "", || {
        black_box(&compressed).decompress()
    });
    let dst = b"Solidus416/hash-to-group";
    assert_eq!(
        SolidusPoint::hash_to_group(b"abc", dst)
            .compress()
            .to_bytes(),
        hex(
            "5601005dd5537c22d40a6ad5c2bf2e84dacef09672bd575dfe3ce3cbc859a1fb7bbcbe4bb82be7de07d4ac1996d507d24c6b2361"
        )
    );
    let hash = SolidusPoint::hash_to_group(MESSAGE, dst);
    assert_eq!(hash.compress().decompress().unwrap(), hash);
    bench.measure("hash_to_group", 1, "", || {
        SolidusPoint::hash_to_group(black_box(MESSAGE), black_box(dst))
    });

    let key = sig::SigningKey::from_bytes(&[0x43; 52]).unwrap();
    let vk = key.verifying_key();
    let aux = [0x7c; 52];
    let signature = key.sign(MESSAGE).unwrap();
    vk.verify(MESSAGE, &signature).unwrap();
    vk.verify(MESSAGE, &key.sign_hedged(MESSAGE, &aux).unwrap())
        .unwrap();
    assert!(vk.verify(b"wrong message", &signature).is_err());
    bench.measure("sig_sign", 1, "", || {
        black_box(&key).sign(black_box(MESSAGE))
    });
    bench.measure(
        "sig_sign_hedged",
        1,
        "Pre-generated auxiliary input",
        || black_box(&key).sign_hedged(black_box(MESSAGE), black_box(&aux)),
    );
    bench.measure("sig_verify", 1, "", || {
        black_box(&vk).verify(black_box(MESSAGE), black_box(&signature))
    });

    let keys: [_; BATCH] =
        std::array::from_fn(|i| sig::SigningKey::from_bytes(&[i as u8 + 1; 52]).unwrap());
    let public_keys = keys.each_ref().map(sig::SigningKey::verifying_key);
    let messages = batch_messages();
    let signatures: [_; BATCH] = std::array::from_fn(|i| keys[i].sign(&messages[i]).unwrap());
    let entries: [sig::BatchEntry<'_>; BATCH] =
        std::array::from_fn(|i| (&public_keys[i], &[][..], &messages[i][..], &signatures[i]));
    let half_entries = entries.map(|(key, ctx, msg, _)| (key, ctx, msg));
    // Reproducible, distinct full-width weights for fixed benchmark fixtures.
    let weights = std::array::from_fn::<_, BATCH, _>(|i| {
        0x9e3779b97f4a7c15f39cc0605cedc835u128.wrapping_mul(i as u128 + 1)
    });
    let mut commitments = [[0; 52]; BATCH];
    sig::verify_batch(&entries, &weights).unwrap();
    let response = sig::aggregate_signatures(&entries, &mut commitments).unwrap();
    sig::verify_half_aggregated(&half_entries, &commitments, &response).unwrap();
    let mut wrong_entries = entries;
    wrong_entries[0].2 = b"wrong message";
    assert!(sig::verify_batch(&wrong_entries, &weights).is_err());
    let mut wrong_half = half_entries;
    wrong_half[0].2 = b"wrong message";
    assert!(sig::verify_half_aggregated(&wrong_half, &commitments, &response).is_err());
    bench.measure(
        "sig_verify_batch_32",
        BATCH,
        "Pre-generated batch weights",
        || sig::verify_batch(black_box(&entries), black_box(&weights)),
    );
    let mut out_commitments = [[0; 52]; BATCH];
    bench.measure("sig_half_aggregate_32", BATCH, "", || {
        sig::aggregate_signatures(black_box(&entries), black_box(&mut out_commitments))
    });
    bench.measure("sig_verify_half_agg_32", BATCH, "", || {
        sig::verify_half_aggregated(
            black_box(&half_entries),
            black_box(&commitments),
            black_box(&response),
        )
    });
}

fn solidus_ifma(bench: &mut Bench) {
    use solidus416::{EdwardsPoint as ScalarPoint, FieldElement, Scalar};
    use solidus416_ifma::{
        EdwardsPoint, EdwardsPoint8, Fe4, Fe8, x416, x416_base, x416_base_batch8, x416_batch8,
    };

    let a = std::array::from_fn(|i| [0x37 + i as u8; 52]);
    let b = std::array::from_fn(|i| [0x69 - i as u8; 52]);
    let a4 = Fe4::from_bytes_mod_p(&a[..4].try_into().unwrap());
    let b4 = Fe4::from_bytes_mod_p(&b[..4].try_into().unwrap());
    let a8 = Fe8::from_bytes_mod_p(&a);
    let b8 = Fe8::from_bytes_mod_p(&b);
    let products: [[u8; 52]; 8] = std::array::from_fn(|i| {
        FieldElement::from_bytes_mod_p(&a[i])
            .mul(&FieldElement::from_bytes_mod_p(&b[i]))
            .to_bytes()
    });
    let squares: [[u8; 52]; 8] =
        std::array::from_fn(|i| FieldElement::from_bytes_mod_p(&a[i]).square().to_bytes());
    assert_eq!(a4.mul(&b4).to_bytes(), products[..4]);
    assert_eq!(a4.square().to_bytes(), squares[..4]);
    assert_eq!(a8.mul(&b8).to_bytes(), products);
    assert_eq!(a8.square().to_bytes(), squares);
    bench.measure("field_mul_x4", 4, "Packed field elements", || {
        black_box(&a4).mul(black_box(&b4))
    });
    bench.measure("field_square_x4", 4, "Packed field elements", || {
        black_box(&a4).square()
    });
    bench.measure("field_mul_x8", 8, "Packed field elements", || {
        black_box(&a8).mul(black_box(&b8))
    });
    bench.measure("field_square_x8", 8, "Packed field elements", || {
        black_box(&a8).square()
    });

    let peers = b.map(|bytes| solidus416::x416_base(&bytes));
    let shared = std::array::from_fn(|i| solidus416::x416(&a[i], &peers[i]));
    assert_eq!(x416(&a[0], &peers[0]), shared[0]);
    assert_eq!(x416_batch8(&a, &peers), shared);
    bench.measure("x416_dh", 1, "X416 Montgomery ladder", || {
        x416(black_box(&a[0]), black_box(&peers[0]))
    });
    bench.measure("x416_dh_batch8", 8, "Eight X416 Montgomery ladders", || {
        x416_batch8(black_box(&a), black_box(&peers))
    });

    let bases = a.map(|bytes| solidus416::x416_base(&bytes));
    assert_eq!(x416_base(&a[0]), bases[0]);
    assert_eq!(x416_base_batch8(&a), bases);
    bench.measure(
        "x416_keygen",
        1,
        "Solidus416 comb and Montgomery conversion",
        || x416_base(black_box(&a[0])),
    );
    bench.measure(
        "x416_keygen_batch8",
        8,
        "Eight X416 basepoint operations",
        || x416_base_batch8(black_box(&a)),
    );

    let scalars = a.map(|bytes| Scalar::from_bytes_mod_order(&bytes));
    let scalar_bytes = scalars.map(|scalar| scalar.to_bytes());
    let point_scalars = b.map(|bytes| Scalar::from_bytes_mod_order(&bytes));
    let ref_points = point_scalars.map(|scalar| ScalarPoint::mul_base(&scalar));
    let points = ref_points.map(|point| {
        let (x, y) = point.to_affine();
        EdwardsPoint::from_affine_bytes(&x.to_bytes(), &y.to_bytes()).unwrap()
    });
    let packed = EdwardsPoint8::pack(&points);
    let base = EdwardsPoint8::mul_base_batch8_bytes(&scalar_bytes).unpack();
    let variable = packed.mul_scalar_batch8_bytes(&scalar_bytes).unpack();
    for i in 0..8 {
        let (x, y) = ScalarPoint::mul_base(&scalars[i]).to_affine();
        let base_expected = (x.to_bytes(), y.to_bytes());
        let (x, y) = ref_points[i].mul_scalar(&scalars[i]).to_affine();
        let variable_expected = (x.to_bytes(), y.to_bytes());
        assert_eq!(base[i].to_affine_bytes(), base_expected);
        assert_eq!(variable[i].to_affine_bytes(), variable_expected);
        assert_eq!(
            EdwardsPoint::mul_base_bytes(&scalar_bytes[i]).to_affine_bytes(),
            base_expected
        );
        assert_eq!(
            points[i]
                .mul_scalar_bytes(&scalar_bytes[i])
                .to_affine_bytes(),
            variable_expected
        );
    }
    bench.measure("group_mul_base", 1, "Precomputed Solidus416 comb", || {
        EdwardsPoint::mul_base_bytes(black_box(&scalar_bytes[0]))
    });
    bench.measure("group_mul_scalar", 1, "Solidus416 projective point", || {
        black_box(&points[0]).mul_scalar_bytes(black_box(&scalar_bytes[0]))
    });
    bench.measure(
        "group_mul_base_batch8",
        8,
        "Precomputed Solidus416 comb",
        || EdwardsPoint8::mul_base_batch8_bytes(black_box(&scalar_bytes)),
    );
    bench.measure(
        "group_mul_scalar_batch8",
        8,
        "Packed Solidus416 points",
        || black_box(&packed).mul_scalar_batch8_bytes(black_box(&scalar_bytes)),
    );
}

#[cfg(not(feature = "solidus-asm"))]
fn solidus_asm(_: &mut Bench) -> io::Result<()> {
    Err(io::Error::other(
        "The solidus416-asm suite requires --features solidus-asm.",
    ))
}

#[cfg(feature = "solidus-asm")]
fn solidus_asm(bench: &mut Bench) -> io::Result<()> {
    use solidus416::{EdwardsPoint, FieldElement, Scalar};
    use solidus416_asm::{AsmBackend, Limbs, X416_BASEPOINT_BYTES};

    fn limbs(bytes: &[u8; 52]) -> Limbs {
        let mut limbs = [0; 8];
        for (index, bytes) in bytes.as_chunks::<13>().0.iter().enumerate() {
            let mut pair = [0; 16];
            pair[..13].copy_from_slice(bytes);
            let pair = u128::from_le_bytes(pair);
            limbs[2 * index] = pair as u64 & ((1 << 52) - 1);
            limbs[2 * index + 1] = (pair >> 52) as u64;
        }
        limbs
    }

    fn field(limbs: &Limbs) -> FieldElement {
        // Interpret weak limbs as an integer, including any bits above radix 2^52.
        let radix = FieldElement::from_u64(1 << 52);
        limbs.iter().rev().fold(FieldElement::ZERO, |value, &limb| {
            value.mul(&radix).add(&FieldElement::from_u64(limb))
        })
    }

    fn scalar_mul(point: &EdwardsPoint, scalar: &[u8; 52]) -> EdwardsPoint {
        let mut result = EdwardsPoint::IDENTITY;
        for byte in scalar.iter().rev() {
            for bit in (0..8).rev() {
                result = result.double();
                if (byte >> bit) & 1 != 0 {
                    result = result.add(point);
                }
            }
        }
        result
    }

    fn assert_point(point: &solidus416_asm::EdwardsPoint, expected: &EdwardsPoint) {
        let (x, y, z, t) = point.to_extended_limbs();
        let (expected_x, expected_y, expected_z, expected_t) = expected.to_extended();
        let z = field(&z);
        assert_ne!(z, FieldElement::ZERO);
        assert_eq!(field(&x).mul(&expected_z), expected_x.mul(&z));
        assert_eq!(field(&y).mul(&expected_z), expected_y.mul(&z));
        assert_eq!(field(&t).mul(&expected_z), expected_t.mul(&z));
    }

    let backend = AsmBackend::detect()
        .ok_or_else(|| io::Error::other("The solidus416-asm suite requires BMI2, ADX, and AVX2."))?;
    let a_bytes = [0x37; 52];
    let b_bytes = [0x69; 52];
    let a = limbs(&a_bytes);
    let b = limbs(&b_bytes);
    let a_field = FieldElement::from_bytes_mod_p(&a_bytes);
    let b_field = FieldElement::from_bytes_mod_p(&b_bytes);
    let constant = 44875;
    assert_eq!(
        field(&backend.field_mul_limbs(&a, &b)),
        a_field.mul(&b_field)
    );
    assert_eq!(field(&backend.field_square_limbs(&a)), a_field.square());
    assert_eq!(
        field(&backend.field_mul_small_limbs(&a, constant)),
        a_field.mul_small(u32::from(constant))
    );
    assert_eq!(field(&backend.field_invert_limbs(&a)), a_field.invert());
    bench.measure("field_mul", 1, "", || {
        backend.field_mul_limbs(black_box(&a), black_box(&b))
    });
    bench.measure("field_square", 1, "", || {
        backend.field_square_limbs(black_box(&a))
    });
    bench.measure("field_mul_small", 1, "", || {
        backend.field_mul_small_limbs(black_box(&a), black_box(constant))
    });
    bench.measure("field_invert", 1, "", || {
        backend.field_invert_limbs(black_box(&a))
    });

    let mut clamped = a_bytes;
    clamped[0] &= 0xfc;
    clamped[51] |= 0x80;
    let public = backend.x416_base(&a_bytes);
    let peer = backend.x416_base(&b_bytes);
    let shared = backend.x416(&a_bytes, &peer);
    assert_eq!(public, backend.ladder(&clamped, &X416_BASEPOINT_BYTES));
    assert_eq!(shared, backend.x416(&b_bytes, &public));
    assert_ne!(shared, [0; 52]);
    bench.measure("x416_dh", 1, "X416 Montgomery ladder", || {
        backend.x416(black_box(&a_bytes), black_box(&peer))
    });
    bench.measure(
        "x416_keygen",
        1,
        "Precomputed Solidus416 comb and Montgomery conversion",
        || backend.x416_base(black_box(&a_bytes)),
    );

    let scalar = Scalar::from_bytes_mod_order(&a_bytes).to_bytes();
    let generator = EdwardsPoint::GENERATOR;
    let reference = generator.double().add(&generator);
    let (x, y, z, t) = reference.to_extended();
    let point = solidus416_asm::EdwardsPoint::from_extended_limbs(
        limbs(&x.to_bytes()),
        limbs(&y.to_bytes()),
        limbs(&z.to_bytes()),
        limbs(&t.to_bytes()),
    );
    assert_point(
        &backend.mul_base_bytes(&scalar),
        &scalar_mul(&generator, &scalar),
    );
    assert_point(
        &backend.solidus_mul_scalar_bytes(&point, &scalar),
        &scalar_mul(&reference, &scalar),
    );
    bench.measure("group_mul_base", 1, "Precomputed Solidus416 comb", || {
        backend.mul_base_bytes(black_box(&scalar))
    });
    bench.measure("group_mul_scalar", 1, "Solidus416 projective point", || {
        backend.solidus_mul_scalar_bytes(black_box(&point), black_box(&scalar))
    });
    Ok(())
}

fn liquidus(bench: &mut Bench) {
    use liquidus416::{FieldElement, Scalar, SubgroupPoint};

    field_benches!(bench, FieldElement);

    let scalar = Scalar::from_bytes_mod_order(&[0x3b; 52]);
    let point = SubgroupPoint::mul_base(&scalar);
    let compressed = point.compress();
    assert_eq!(point, SubgroupPoint::GENERATOR.mul_scalar(&scalar));
    assert_eq!(
        point.mul_scalar(&scalar),
        SubgroupPoint::mul_base(&scalar.mul(&scalar))
    );
    assert_eq!(
        SubgroupPoint::from_bytes(compressed.as_bytes()).unwrap(),
        point
    );
    bench.measure("subgroup_mul_base", 1, "", || {
        SubgroupPoint::mul_base(black_box(&scalar))
    });
    bench.measure("subgroup_mul_scalar", 1, "", || {
        black_box(&point).mul_scalar(black_box(&scalar))
    });
    bench.measure("subgroup_compress", 1, "", || black_box(&point).compress());
    bench.measure(
        "subgroup_from_bytes",
        1,
        "Includes prime-order check",
        || SubgroupPoint::from_bytes(black_box(compressed.as_bytes())),
    );
    let dst = b"Liquidus416/hash-to-curve";
    // Known answer from spec/liquidus416_test_vectors.json.
    assert_eq!(
        SubgroupPoint::hash_to_curve(b"abc", dst).to_bytes(),
        hex(
            "54e86d1c21f081b063c45378eab22431d4f319a41b69796549a4a4d6adab45fe3ad4a964a58ba2f065fd61239d4bd9978009e43c"
        )
    );
    let hash = SubgroupPoint::hash_to_curve(MESSAGE, dst);
    assert_eq!(SubgroupPoint::from_bytes(&hash.to_bytes()).unwrap(), hash);
    bench.measure("subgroup_hash_to_curve", 1, "", || {
        SubgroupPoint::hash_to_curve(black_box(MESSAGE), black_box(dst))
    });
}

fn p384(bench: &mut Bench) {
    use p384::ecdsa::signature::{Signer, Verifier};
    use p384::ecdsa::{Signature, SigningKey};
    use p384::elliptic_curve::group::Group;
    use p384::elliptic_curve::sec1::{FromSec1Point, ToSec1Point};
    use p384::{AffinePoint, ProjectivePoint, PublicKey, Sec1Point, SecretKey};

    let secret = SecretKey::from_slice(&[0x3b; 48]).unwrap();
    let peer_secret = SecretKey::from_slice(&[0x79; 48]).unwrap();
    let public = secret.public_key();
    let peer = peer_secret.public_key();
    assert_eq!(
        secret.diffie_hellman(&peer).raw_secret_bytes(),
        peer_secret.diffie_hellman(&public).raw_secret_bytes()
    );
    bench.measure(
        "ecdh_keygen",
        1,
        "Public-key derivation from a pre-generated secret",
        || black_box(&secret).public_key(),
    );
    bench.measure("ecdh_dh", 1, "", || {
        black_box(&secret).diffie_hellman(black_box(&peer))
    });

    let scalar = *secret.to_nonzero_scalar().as_ref();
    let point = ProjectivePoint::mul_by_generator(&scalar);
    let compressed = point.to_affine().to_sec1_point(true);
    assert_eq!(point.to_affine(), *public.as_affine());
    assert_eq!(
        point * scalar,
        ProjectivePoint::mul_by_generator(&(scalar * scalar))
    );
    assert_eq!(
        PublicKey::from_sec1_bytes(compressed.as_bytes()).unwrap(),
        public
    );
    assert_eq!(
        AffinePoint::from_sec1_point(&compressed).unwrap(),
        point.to_affine()
    );
    bench.measure("group_mul_base", 1, "", || {
        ProjectivePoint::mul_by_generator(black_box(&scalar))
    });
    bench.measure("group_mul_scalar", 1, "", || {
        black_box(point) * black_box(scalar)
    });
    bench.measure(
        "group_compress",
        1,
        "SEC1 compressed encoding from projective point",
        || black_box(&point).to_affine().to_sec1_point(true),
    );
    bench.measure("group_decompress", 1, "SEC1 compressed decoding", || {
        Sec1Point::from_bytes(black_box(compressed.as_bytes()))
            .map(|encoded| AffinePoint::from_sec1_point(&encoded))
    });

    let key = SigningKey::from(secret);
    let vk = key.verifying_key();
    let signature: Signature = key.sign(MESSAGE);
    vk.verify(MESSAGE, &signature).unwrap();
    assert!(vk.verify(b"wrong message", &signature).is_err());
    bench.measure(
        "ecdsa_sign",
        1,
        "Deterministic ECDSA with SHA-384",
        || -> Signature { black_box(&key).sign(black_box(MESSAGE)) },
    );
    bench.measure("ecdsa_verify", 1, "SHA-384; fixed-width signature", || {
        black_box(vk).verify(black_box(MESSAGE), black_box(&signature))
    });
}

fn p521(bench: &mut Bench) {
    use p521::ecdsa::signature::{Signer, Verifier};
    use p521::ecdsa::{Signature, SigningKey};
    use p521::elliptic_curve::group::Group;
    use p521::elliptic_curve::sec1::{FromSec1Point, ToSec1Point};
    use p521::{AffinePoint, ProjectivePoint, PublicKey, Sec1Point, SecretKey};

    let mut secret_bytes = [0x3bu8; 66];
    secret_bytes[0] = 0x01;
    let mut peer_secret_bytes = [0x79u8; 66];
    peer_secret_bytes[0] = 0x01;
    let secret = SecretKey::from_slice(&secret_bytes).unwrap();
    let peer_secret = SecretKey::from_slice(&peer_secret_bytes).unwrap();
    let public = secret.public_key();
    let peer = peer_secret.public_key();
    assert_eq!(
        secret.diffie_hellman(&peer).raw_secret_bytes(),
        peer_secret.diffie_hellman(&public).raw_secret_bytes()
    );
    bench.measure(
        "ecdh_keygen",
        1,
        "Public-key derivation from a pre-generated secret",
        || black_box(&secret).public_key(),
    );
    bench.measure("ecdh_dh", 1, "", || {
        black_box(&secret).diffie_hellman(black_box(&peer))
    });

    let scalar = *secret.to_nonzero_scalar().as_ref();
    let point = ProjectivePoint::mul_by_generator(&scalar);
    let compressed = point.to_affine().to_sec1_point(true);
    assert_eq!(point.to_affine(), *public.as_affine());
    assert_eq!(
        point * scalar,
        ProjectivePoint::mul_by_generator(&(scalar * scalar))
    );
    assert_eq!(
        PublicKey::from_sec1_bytes(compressed.as_bytes()).unwrap(),
        public
    );
    assert_eq!(
        AffinePoint::from_sec1_point(&compressed).unwrap(),
        point.to_affine()
    );
    bench.measure("group_mul_base", 1, "", || {
        ProjectivePoint::mul_by_generator(black_box(&scalar))
    });
    bench.measure("group_mul_scalar", 1, "", || {
        black_box(point) * black_box(scalar)
    });
    bench.measure(
        "group_compress",
        1,
        "SEC1 compressed encoding from projective point",
        || black_box(&point).to_affine().to_sec1_point(true),
    );
    bench.measure("group_decompress", 1, "SEC1 compressed decoding", || {
        Sec1Point::from_bytes(black_box(compressed.as_bytes()))
            .map(|encoded| AffinePoint::from_sec1_point(&encoded))
    });

    let key = SigningKey::from(secret);
    let vk = key.verifying_key();
    let signature: Signature = key.sign(MESSAGE);
    vk.verify(MESSAGE, &signature).unwrap();
    assert!(vk.verify(b"wrong message", &signature).is_err());
    bench.measure(
        "ecdsa_sign",
        1,
        "Deterministic ECDSA with SHA-512",
        || -> Signature { black_box(&key).sign(black_box(MESSAGE)) },
    );
    bench.measure("ecdsa_verify", 1, "SHA-512; fixed-width signature", || {
        black_box(vk).verify(black_box(MESSAGE), black_box(&signature))
    });
}

fn aws_lc(bench: &mut Bench) {
    use aws_lc_rs::agreement::{self, PrivateKey, UnparsedPublicKey};
    use aws_lc_rs::rand::SystemRandom;
    use aws_lc_rs::signature::{
        ECDSA_P384_SHA384_ASN1, ECDSA_P384_SHA384_ASN1_SIGNING, ECDSA_P521_SHA512_ASN1,
        ECDSA_P521_SHA512_ASN1_SIGNING, ED25519, EcdsaKeyPair, Ed25519KeyPair, KeyPair,
        UnparsedPublicKey as SignaturePublicKey,
    };

    fn agree_fixture(
        algorithm: &'static agreement::Algorithm,
        secret: &[u8],
        peer_secret: &[u8],
    ) -> (PrivateKey, Vec<u8>, Vec<u8>) {
        let alice = PrivateKey::from_private_key(algorithm, secret).unwrap();
        let bob = PrivateKey::from_private_key(algorithm, peer_secret).unwrap();
        let bob_public = bob.compute_public_key().unwrap().as_ref().to_vec();
        let peer = UnparsedPublicKey::new(algorithm, bob_public.as_slice());
        let shared = agreement::agree(&alice, peer, (), |value| Ok(value.to_vec())).unwrap();
        assert!(shared.iter().any(|&b| b != 0));
        (alice, bob_public, shared)
    }

    let (x_secret, x_peer_bytes, x_shared) =
        agree_fixture(&agreement::X25519, &[0x3b; 32], &[0x79; 32]);
    let x_peer = UnparsedPublicKey::new(&agreement::X25519, x_peer_bytes.as_slice());
    let x_reverse = {
        let peer = PrivateKey::from_private_key(&agreement::X25519, &[0x79; 32]).unwrap();
        let public = PrivateKey::from_private_key(&agreement::X25519, &[0x3b; 32])
            .unwrap()
            .compute_public_key()
            .unwrap();
        let encoded = UnparsedPublicKey::new(&agreement::X25519, public.as_ref());
        agreement::agree(&peer, encoded, (), |value| Ok(value.to_vec())).unwrap()
    };
    assert_eq!(x_shared, x_reverse);
    bench.measure(
        "x25519_dh",
        1,
        "Reusable PrivateKey, peer parsing required by API",
        || {
            agreement::agree(&x_secret, black_box(x_peer), (), |value| {
                Ok::<_, ()>(black_box(value[0]))
            })
        },
    );

    let rng = SystemRandom::new();
    let ed_key = Ed25519KeyPair::from_seed_unchecked(&[0x43; 32]).unwrap();
    let ed_public = SignaturePublicKey::new(&ED25519, ed_key.public_key().as_ref());
    let ed_signature = ed_key.sign(MESSAGE);
    ed_public.verify(MESSAGE, ed_signature.as_ref()).unwrap();
    assert!(
        ed_public
            .verify(b"wrong message", ed_signature.as_ref())
            .is_err()
    );
    bench.measure("ed25519_sign", 1, "Pre-generated key pair", || {
        black_box(&ed_key).sign(black_box(MESSAGE))
    });
    bench.measure(
        "ed25519_verify",
        1,
        "UnparsedPublicKey per call (API requirement)",
        || ed_public.verify(black_box(MESSAGE), black_box(ed_signature.as_ref())),
    );

    let (p384_secret, p384_peer_bytes, p384_shared) =
        agree_fixture(&agreement::ECDH_P384, &[0x3b; 48], &[0x79; 48]);
    let p384_peer = UnparsedPublicKey::new(&agreement::ECDH_P384, p384_peer_bytes.as_slice());
    let p384_reverse = {
        let peer = PrivateKey::from_private_key(&agreement::ECDH_P384, &[0x79; 48]).unwrap();
        let public = PrivateKey::from_private_key(&agreement::ECDH_P384, &[0x3b; 48])
            .unwrap()
            .compute_public_key()
            .unwrap();
        let encoded = UnparsedPublicKey::new(&agreement::ECDH_P384, public.as_ref());
        agreement::agree(&peer, encoded, (), |value| Ok(value.to_vec())).unwrap()
    };
    assert_eq!(p384_shared, p384_reverse);
    bench.measure(
        "p384_ecdh_dh",
        1,
        "Reusable PrivateKey, peer parsing required by API",
        || {
            agreement::agree(&p384_secret, black_box(p384_peer), (), |value| {
                Ok::<_, ()>(black_box(value[0]))
            })
        },
    );

    let mut p521_secret_bytes = [0x3bu8; 66];
    p521_secret_bytes[0] = 0x01;
    let mut p521_peer_secret_bytes = [0x79u8; 66];
    p521_peer_secret_bytes[0] = 0x01;
    let (p521_secret, p521_peer_bytes, p521_shared) = agree_fixture(
        &agreement::ECDH_P521,
        &p521_secret_bytes,
        &p521_peer_secret_bytes,
    );
    let p521_peer = UnparsedPublicKey::new(&agreement::ECDH_P521, p521_peer_bytes.as_slice());
    let p521_reverse = {
        let peer =
            PrivateKey::from_private_key(&agreement::ECDH_P521, &p521_peer_secret_bytes).unwrap();
        let public = PrivateKey::from_private_key(&agreement::ECDH_P521, &p521_secret_bytes)
            .unwrap()
            .compute_public_key()
            .unwrap();
        let encoded = UnparsedPublicKey::new(&agreement::ECDH_P521, public.as_ref());
        agreement::agree(&peer, encoded, (), |value| Ok(value.to_vec())).unwrap()
    };
    assert_eq!(p521_shared, p521_reverse);
    bench.measure(
        "p521_ecdh_dh",
        1,
        "Reusable PrivateKey, peer parsing required by API",
        || {
            agreement::agree(&p521_secret, black_box(p521_peer), (), |value| {
                Ok::<_, ()>(black_box(value[0]))
            })
        },
    );

    let p384_key = EcdsaKeyPair::generate(&ECDSA_P384_SHA384_ASN1_SIGNING).unwrap();
    let p384_public =
        SignaturePublicKey::new(&ECDSA_P384_SHA384_ASN1, p384_key.public_key().as_ref());
    let p384_signature = p384_key.sign(&rng, MESSAGE).unwrap();
    p384_public
        .verify(MESSAGE, p384_signature.as_ref())
        .unwrap();
    assert!(
        p384_public
            .verify(b"wrong message", p384_signature.as_ref())
            .is_err()
    );
    bench.measure(
        "p384_ecdsa_sign",
        1,
        "SHA-384 ASN.1 ECDSA with pre-generated key",
        || black_box(&p384_key).sign(black_box(&rng), black_box(MESSAGE)),
    );
    bench.measure("p384_ecdsa_verify", 1, "SHA-384 ASN.1 ECDSA", || {
        p384_public.verify(black_box(MESSAGE), black_box(p384_signature.as_ref()))
    });

    let p521_key = EcdsaKeyPair::generate(&ECDSA_P521_SHA512_ASN1_SIGNING).unwrap();
    let p521_public =
        SignaturePublicKey::new(&ECDSA_P521_SHA512_ASN1, p521_key.public_key().as_ref());
    let p521_signature = p521_key.sign(&rng, MESSAGE).unwrap();
    p521_public
        .verify(MESSAGE, p521_signature.as_ref())
        .unwrap();
    assert!(
        p521_public
            .verify(b"wrong message", p521_signature.as_ref())
            .is_err()
    );
    bench.measure(
        "p521_ecdsa_sign",
        1,
        "SHA-512 ASN.1 ECDSA with pre-generated key",
        || black_box(&p521_key).sign(black_box(&rng), black_box(MESSAGE)),
    );
    bench.measure("p521_ecdsa_verify", 1, "SHA-512 ASN.1 ECDSA", || {
        p521_public.verify(black_box(MESSAGE), black_box(p521_signature.as_ref()))
    });
}

fn goldilocks(bench: &mut Bench) {
    use ed448_goldilocks::elliptic_curve::{bigint::U448, scalar::FromUintUnchecked};
    use ed448_goldilocks::{DecafPoint, DecafScalar, EdwardsScalar, MontgomeryPoint, SigningKey};

    fn x448_scalar(mut bytes: [u8; 56]) -> EdwardsScalar {
        // The Montgomery ladder reads all 448 bits. Preserve the RFC 7748
        // clamped integer without reducing it modulo the Edwards group order.
        bytes[0] &= 252;
        bytes[55] |= 128;
        EdwardsScalar::from_uint_unchecked(U448::from_le_slice(&bytes))
    }
    // RFC 7748 section 6.2.
    let secret = x448_scalar(hex(
        "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b",
    ));
    let peer_secret = x448_scalar(hex(
        "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d",
    ));
    let public = &MontgomeryPoint::GENERATOR * &secret;
    let peer = &MontgomeryPoint::GENERATOR * &peer_secret;
    let shared = &peer * &secret;
    assert_eq!(shared, &public * &peer_secret);
    assert_eq!(
        shared.0,
        hex(
            "07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282bb60c0b56fd2464c335543936521c24403085d59a449a5037514a879d"
        )
    );
    bench.measure(
        "x448_keygen",
        1,
        "Montgomery basepoint multiplication",
        || &MontgomeryPoint::GENERATOR * black_box(&secret),
    );
    bench.measure(
        "x448_dh",
        1,
        "Montgomery ladder with pre-clamped scalar",
        || black_box(&peer) * black_box(&secret),
    );

    let scalar = DecafScalar::from_canonical_bytes(&[0x3b; 56].into()).unwrap();
    let point = DecafPoint::GENERATOR * scalar;
    let compressed = point.compress();
    assert_ne!(point, DecafPoint::IDENTITY);
    assert_eq!(point * scalar, DecafPoint::GENERATOR * (scalar * scalar));
    assert_eq!(point + point, DecafPoint::GENERATOR * (scalar + scalar));
    assert_eq!(compressed.decompress().unwrap(), point);
    bench.measure(
        "decaf_mul_base",
        1,
        "DecafPoint generator multiplication; no precomputed base table",
        || black_box(DecafPoint::GENERATOR) * black_box(scalar),
    );
    bench.measure("decaf_mul_scalar", 1, "", || {
        black_box(point) * black_box(scalar)
    });
    bench.measure("decaf_compress", 1, "", || black_box(&point).compress());
    bench.measure("decaf_decompress", 1, "", || {
        black_box(&compressed).decompress()
    });

    let key = SigningKey::try_from(&[0x43; 57][..]).unwrap();
    let vk = key.verifying_key();
    let signature = key.sign_raw(MESSAGE);
    vk.verify_raw(&signature, MESSAGE).unwrap();
    assert!(vk.verify_raw(&signature, b"wrong message").is_err());
    bench.measure("ed448_sign", 1, "", || {
        black_box(&key).sign_raw(black_box(MESSAGE))
    });
    bench.measure("ed448_verify", 1, "", || {
        black_box(&vk).verify_raw(black_box(&signature), black_box(MESSAGE))
    });
}

fn batch_messages() -> [[u8; 64]; BATCH] {
    std::array::from_fn(|i| {
        let mut message = *MESSAGE;
        message[0] = i as u8;
        message
    })
}

fn dalek(bench: &mut Bench) {
    use curve25519_dalek::{
        constants::RISTRETTO_BASEPOINT_POINT, ristretto::RistrettoPoint, scalar::Scalar,
    };
    use ed25519_dalek::{Signer, SigningKey, verify_batch};
    use x25519_dalek::{PublicKey, StaticSecret};

    let secret = StaticSecret::from([0x3b; 32]);
    let peer_secret = StaticSecret::from([0x79; 32]);
    let public = PublicKey::from(&secret);
    let peer = PublicKey::from(&peer_secret);
    assert_eq!(
        secret.diffie_hellman(&peer).as_bytes(),
        peer_secret.diffie_hellman(&public).as_bytes()
    );
    assert!(secret.diffie_hellman(&peer).was_contributory());
    bench.measure(
        "x25519_keygen",
        1,
        "Public-key derivation from a pre-generated secret",
        || PublicKey::from(black_box(&secret)),
    );
    bench.measure("x25519_dh", 1, "", || {
        black_box(&secret).diffie_hellman(black_box(&peer))
    });

    let scalar = Scalar::from_bytes_mod_order([0x3b; 32]);
    let point = RistrettoPoint::mul_base(&scalar);
    let compressed = point.compress();
    assert_eq!(point, RISTRETTO_BASEPOINT_POINT * scalar);
    assert_eq!(point * scalar, RistrettoPoint::mul_base(&(scalar * scalar)));
    assert_eq!(compressed.decompress().unwrap(), point);
    bench.measure("ristretto_mul_base", 1, "", || {
        RistrettoPoint::mul_base(black_box(&scalar))
    });
    bench.measure("ristretto_mul_scalar", 1, "", || {
        black_box(point) * black_box(scalar)
    });
    bench.measure("ristretto_compress", 1, "", || black_box(&point).compress());
    bench.measure("ristretto_decompress", 1, "", || {
        black_box(&compressed).decompress()
    });

    let key = SigningKey::from_bytes(&[0x43; 32]);
    let vk = key.verifying_key();
    let signature = key.sign(MESSAGE);
    vk.verify_strict(MESSAGE, &signature).unwrap();
    assert!(vk.verify_strict(b"wrong message", &signature).is_err());
    bench.measure("ed25519_sign", 1, "", || {
        black_box(&key).sign(black_box(MESSAGE))
    });
    bench.measure("ed25519_verify_strict", 1, "", || {
        black_box(&vk).verify_strict(black_box(MESSAGE), black_box(&signature))
    });

    let keys: [_; BATCH] = std::array::from_fn(|i| SigningKey::from_bytes(&[i as u8 + 1; 32]));
    let public_keys = keys.each_ref().map(SigningKey::verifying_key);
    let messages = batch_messages();
    let signatures: [_; BATCH] = std::array::from_fn(|i| keys[i].sign(&messages[i]));
    let messages = messages.each_ref().map(|msg| &msg[..]);
    verify_batch(&messages, &signatures, &public_keys).unwrap();
    let mut wrong_messages = messages;
    wrong_messages[0] = b"wrong message";
    assert!(verify_batch(&wrong_messages, &signatures, &public_keys).is_err());
    bench.measure("ed25519_verify_batch_32", BATCH, "", || {
        verify_batch(
            black_box(&messages),
            black_box(&signatures),
            black_box(&public_keys),
        )
    });
}
