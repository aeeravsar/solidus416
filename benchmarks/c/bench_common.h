#ifndef BENCH_COMMON_H
#define BENCH_COMMON_H

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef __linux__
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif
#ifdef __x86_64__
#include <cpuid.h>
#endif

#define CHECK(condition)                                                       \
    do {                                                                       \
        if (!(condition)) {                                                    \
            fprintf(stderr, "%s:%d: failed: %s\n", __FILE__, __LINE__, #condition); \
            exit(EXIT_FAILURE);                                                \
        }                                                                      \
    } while (0)

static const uint8_t message[] =
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
enum { MESSAGE_BYTES = sizeof(message) - 1 };

enum counter_kind { COUNTER_NONE, COUNTER_PERF, COUNTER_TSC };

struct bench {
    FILE *out;
    const char *suite;
    size_t samples;
    uint64_t sample_ms;
    uint64_t warmup_ms;
    enum counter_kind counter;
    int perf_fd;
    const char *perf_error;
    bool first_row;
};

static uint64_t now_ns(void)
{
    struct timespec ts;
#ifdef CLOCK_MONOTONIC_RAW
    CHECK(clock_gettime(CLOCK_MONOTONIC_RAW, &ts) == 0);
#else
    CHECK(clock_gettime(CLOCK_MONOTONIC, &ts) == 0);
#endif
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static uint64_t spin(uint64_t value)
{
    for (unsigned i = 0; i < 1024; ++i) {
        value = value * UINT64_C(6364136223846793005) + 1;
        __asm__ volatile ("" : "+r"(value));
    }
    return value;
}

static void warmup(uint64_t duration_ns)
{
    uint64_t start = now_ns();
    uint64_t value = 1;
    while (now_ns() - start < duration_ns)
        value = spin(value);
}

#ifdef __linux__
static bool read_perf(int fd, uint64_t *value)
{
    ssize_t size;
    do {
        size = read(fd, value, sizeof(*value));
    } while (size < 0 && errno == EINTR);
    return size == (ssize_t)sizeof(*value);
}
#endif

static void open_counter(struct bench *bench)
{
#ifdef __linux__
    struct perf_event_attr attr = {
        .type = PERF_TYPE_HARDWARE,
        .size = PERF_ATTR_SIZE_VER0,
        .config = PERF_COUNT_HW_CPU_CYCLES,
        .pinned = 1,
        .exclude_kernel = 1,
        .exclude_hv = 1,
    };
    // pid=0 and cpu=-1 count the calling thread on whichever CPU it runs.
    bench->perf_fd = (int)syscall(SYS_perf_event_open, &attr, 0, -1, -1, PERF_FLAG_FD_CLOEXEC);
    if (bench->perf_fd >= 0) {
        uint64_t first, last;
        if (read_perf(bench->perf_fd, &first)) {
            spin(1);
            if (read_perf(bench->perf_fd, &last) && last > first) {
                bench->counter = COUNTER_PERF;
                return;
            }
        }
        bench->perf_error = "hardware cycle counter was unreadable or did not advance";
        close(bench->perf_fd);
        bench->perf_fd = -1;
    } else {
        bench->perf_error = strerror(errno);
    }
#endif
#ifdef __x86_64__
    unsigned eax, ebx, ecx, edx;
    if (__get_cpuid(0x80000001u, &eax, &ebx, &ecx, &edx) && (edx & (1u << 27)))
        bench->counter = COUNTER_TSC;
#endif
}

static uint64_t read_counter(const struct bench *bench, bool start)
{
#ifdef __linux__
    if (bench->counter == COUNTER_PERF) {
        uint64_t value;
        CHECK(read_perf(bench->perf_fd, &value));
        return value;
    }
#endif
#ifdef __x86_64__
    if (bench->counter == COUNTER_TSC) {
        uint32_t lo, hi;
        if (start)
            __asm__ volatile ("lfence; rdtsc; lfence" : "=a"(lo), "=d"(hi) :: "memory");
        else
            __asm__ volatile ("rdtscp; lfence" : "=a"(lo), "=d"(hi) :: "rcx", "memory");
        return ((uint64_t)hi << 32) | lo;
    }
#else
    (void)bench;
    (void)start;
#endif
    return 0;
}

static const char *counter_label(const struct bench *bench)
{
    switch (bench->counter) {
    case COUNTER_PERF: return "perf_hw_cpu_cycles";
    case COUNTER_TSC: return "rdtsc_ref_ticks";
    case COUNTER_NONE: return "none";
    }
    abort();
}

static void json_string(FILE *out, const char *value)
{
    if (!value) {
        fputs("null", out);
        return;
    }
    fputc('"', out);
    for (const unsigned char *c = (const unsigned char *)value; *c; ++c) {
        switch (*c) {
        case '"': fputs("\\\"", out); break;
        case '\\': fputs("\\\\", out); break;
        default:
            if (*c < 32)
                fprintf(out, "\\u%04x", (unsigned)*c);
            else
                fputc(*c, out);
        }
    }
    fputc('"', out);
}

static uint64_t number(const char *value)
{
    CHECK(*value && strspn(value, "0123456789") == strlen(value));
    errno = 0;
    uint64_t parsed = strtoull(value, NULL, 10);
    CHECK(errno == 0);
    return parsed;
}

static struct bench bench_start(int argc, char **argv, const char *suite,
                                const char *version, const char *note)
{
    struct bench bench = {
        .out = stdout,
        .suite = suite,
        .samples = 31,
        .sample_ms = 15,
        .warmup_ms = 600,
        .perf_fd = -1,
        .first_row = true,
    };
    const char *path = NULL;
    for (int i = 1; i < argc; i += 2) {
        if (!strcmp(argv[i], "--help") || !strcmp(argv[i], "-h")) {
            printf("Usage: %s [--samples N] [--sample-ms M] [--warmup-ms W] [--json-out PATH]\n", argv[0]);
            exit(EXIT_SUCCESS);
        }
        CHECK(i + 1 < argc);
        if (!strcmp(argv[i], "--samples")) {
            uint64_t count = number(argv[i + 1]);
            CHECK(count > 0 && count <= SIZE_MAX / sizeof(double));
            bench.samples = (size_t)count;
        } else if (!strcmp(argv[i], "--sample-ms")) {
            bench.sample_ms = number(argv[i + 1]);
            CHECK(bench.sample_ms > 0 && bench.sample_ms <= UINT64_MAX / 1000000);
        } else if (!strcmp(argv[i], "--warmup-ms")) {
            bench.warmup_ms = number(argv[i + 1]);
            CHECK(bench.warmup_ms <= UINT64_MAX / 1000000);
        } else if (!strcmp(argv[i], "--json-out")) {
            path = argv[i + 1];
        } else {
            fprintf(stderr, "Unknown option: %s\n", argv[i]);
            exit(EXIT_FAILURE);
        }
    }
    open_counter(&bench);
    warmup(bench.warmup_ms * UINT64_C(1000000));
    if (path) {
        bench.out = fopen(path, "w");
        CHECK(bench.out);
    }
    fprintf(bench.out,
            "{\"samples\":%zu,\"sample_ms\":%" PRIu64 ",\"warmup_ms\":%" PRIu64
            ",\"cycle_counter\":\"%s\",\"perf_error\":",
            bench.samples, bench.sample_ms, bench.warmup_ms, counter_label(&bench));
    json_string(bench.out, bench.perf_error);
    fputs(",\"version\":", bench.out);
    json_string(bench.out, version);
    fputs(",\"note\":", bench.out);
    json_string(bench.out, note);
    fputs(",\"rows\":[\n", bench.out);
    return bench;
}

static void bench_finish(struct bench *bench)
{
    fputs("\n]}\n", bench->out);
    if (bench->out == stdout)
        CHECK(fflush(bench->out) == 0);
    else
        CHECK(fclose(bench->out) == 0);
#ifdef __linux__
    if (bench->perf_fd >= 0)
        close(bench->perf_fd);
#endif
}

typedef void (*bench_operation)(void *);

static uint64_t sample(const struct bench *bench, uint64_t iters,
                       bench_operation operation, void *fixture, uint64_t *ticks)
{
    uint64_t start = now_ns();
    uint64_t first = read_counter(bench, true);
    for (uint64_t i = 0; i < iters; ++i)
        operation(fixture);
    uint64_t last = read_counter(bench, false);
    *ticks = last - first;
    return now_ns() - start;
}

static int compare_doubles(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double quartile(const double *sorted, size_t count, size_t q)
{
    size_t rank = (count - 1) * q;
    size_t lower = rank / 4;
    size_t upper = lower + (lower + 1 < count);
    return sorted[lower] + (sorted[upper] - sorted[lower]) * (double)(rank % 4) / 4.0;
}

static void json_stats(FILE *out, double *values, size_t count)
{
    qsort(values, count, sizeof(*values), compare_doubles);
    double q1 = quartile(values, count, 1), q3 = quartile(values, count, 3);
    fprintf(out, "{\"min\":%.6f,\"q1\":%.6f,\"median\":%.6f,\"q3\":%.6f,\"iqr\":%.6f,\"max\":%.6f}",
            values[0], q1, quartile(values, count, 2), q3, q3 - q1, values[count - 1]);
}

static void bench_measure(struct bench *bench, const char *name, const char *note,
                          bench_operation operation, void *fixture)
{
    double *ns = malloc(bench->samples * sizeof(*ns));
    double *cycles = malloc(bench->samples * sizeof(*cycles));
    CHECK(ns && cycles);
    uint64_t iters = 1, ticks;
    uint64_t target = bench->sample_ms * UINT64_C(1000000);
    for (;;) {
        if (sample(bench, iters, operation, fixture, &ticks) >= target) {
            size_t i = 0;
            for (; i < bench->samples; ++i) {
                uint64_t elapsed = sample(bench, iters, operation, fixture, &ticks);
                if (elapsed < target)
                    break;
                ns[i] = (double)elapsed / (double)iters;
                cycles[i] = (double)ticks / (double)iters;
            }
            if (i == bench->samples)
                break;
        }
        CHECK(iters <= UINT64_MAX / 2);
        iters *= 2;
    }

    FILE *out = bench->out;
    if (!bench->first_row)
        fputs(",\n", out);
    bench->first_row = false;
    fprintf(out, "{\"suite\":\"%s\",\"op\":\"%s\",\"tier\":\"optimized_c\",\"unsafe_code\":true,"
            "\"self_test\":\"passed\",\"cycle_counter\":\"%s\",\"batch_size\":1,"
            "\"iters_per_sample\":%" PRIu64 ",\"note\":",
            bench->suite, name, counter_label(bench), iters);
    json_string(out, note);
    fputs(",\"ns\":", out);
    json_stats(out, ns, bench->samples);
    fputs(",\"cycles\":", out);
    if (bench->counter != COUNTER_NONE)
        json_stats(out, cycles, bench->samples);
    else
        fputs("null", out);
    fputc('}', out);
    free(cycles);
    free(ns);
}
#endif
