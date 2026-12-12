#!/usr/bin/env bash
set -euo pipefail

skip_liquidus416=false
reverify_rigidity=false
for arg in "$@"; do
    case "$arg" in
        --skip-liquidus416) skip_liquidus416=true ;;
        --reverify-rigidity) reverify_rigidity=true ;;
        *)
            printf 'Usage: %s [--skip-liquidus416] [--reverify-rigidity]\n' "$0" >&2
            exit 2
            ;;
    esac
done

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

workers=${WORKERS:-$(nproc)}
if [[ ! "$workers" =~ ^[1-9][0-9]*$ ]]; then
    printf 'WORKERS must be a positive integer.\n' >&2
    exit 2
fi

ensure_seadata() (
    cache=.cache/pari_data
    seadata="$cache/data/seadata"
    seadata_sha256=c9282a525ea3f92c1f9c6c69e37ac5a87b48fb9ccd943cfd7c881a3851195833
    if [[ ! -f "$seadata/sea499" ]]; then
        mkdir -p -- "$cache"
        staging=$(mktemp -d "$cache/seadata.XXXXXX")
        trap 'rm -rf -- "$staging"' EXIT
        curl --fail --silent --show-error --location --retry 3 \
            --output "$staging/seadata.tgz" https://pari.math.u-bordeaux.fr/pub/pari/packages/seadata.tgz
        printf '%s  %s\n' "$seadata_sha256" "$staging/seadata.tgz" | sha256sum -c - >/dev/null || {
            printf 'SHA-256 verification failed for PARI seadata.tgz.\n' >&2
            exit 1
        }
        tar -xzf "$staging/seadata.tgz" -C "$staging"
        marker="$staging/data/seadata/sea499"
        if [[ ! -f "$marker" ]]; then
            printf 'PARI seadata archive is missing sea499.\n' >&2
            exit 1
        fi
        mkdir -p -- "$seadata"
        for file in "$staging/data/seadata/"*; do
            if [[ "$file" != "$marker" ]]; then
                mv -fT -- "$file" "$seadata/${file##*/}"
            fi
        done
        mv -fT -- "$marker" "$seadata/sea499"
        rm -rf -- "$staging"
        trap - EXIT
    fi
)
ensure_seadata
datadir=.cache/pari_data/data
if [[ -n "${PYTHON:-}" ]]; then
    read -r -a python <<< "$PYTHON"
elif command -v uv >/dev/null 2>&1; then
    python=(uv run --with cypari python3)
else
    python=(python3)
fi
search=("${python[@]}" scripts/search_curve.py --workers "$workers" --pari-datadir "$datadir" --defer-factor --chunk-size 4)
certify=("${python[@]}" scripts/certify_safecurves.py)
prove=("${certify[@]}" --workers "$workers" --pari-datadir "$datadir")

printf 'Using %s workers.\n' "$workers" >&2
for tool in yafu ecm cado-nfs.py; do
    if tool_path=$(command -v "$tool"); then
        printf '%s: %s\n' "$tool" "$tool_path" >&2
    else
        printf '%s: unavailable\n' "$tool" >&2
    fi
done
if "${python[@]}" -c 'from cypari import pari'; then
    printf 'cypari: available\n' >&2
else
    printf 'cypari: unavailable\n' >&2
    exit 1
fi

curve_search=spec/solidus416_search.json
curve_cert=spec/solidus416_cert.json
if [[ ! -f "$curve_cert" ]]; then
    if [[ ! -f "$curve_search" ]]; then
        "${search[@]}" --curve solidus416 --out "$curve_search"
    fi
    "${prove[@]}" --prove "$curve_search" --out "$curve_cert"
fi
"${certify[@]}" --verify "$curve_cert"

if ! "$skip_liquidus416"; then
    n416=$("${python[@]}" -c 'import json, sys; print(json.load(sys.stdin)["n"])' < "$curve_cert")
    liquidus416_search=spec/liquidus416_search.json
    liquidus416_cert=spec/liquidus416_cert.json
    if [[ ! -f "$liquidus416_cert" ]]; then
        if [[ ! -f "$liquidus416_search" ]]; then
            "${search[@]}" --curve liquidus416 --prime "$n416" --out "$liquidus416_search"
        fi
        "${prove[@]}" --prove "$liquidus416_search" --out "$liquidus416_cert"
    fi
    "${certify[@]}" --verify "$liquidus416_cert"
fi

if "$reverify_rigidity"; then
    result=$("${search[@]}" --curve solidus416 --start-k 1 --max-k 44875)
    first_k=$("${python[@]}" -c 'import json, sys; print(json.load(sys.stdin)["k"])' <<< "$result")
    if [[ "$first_k" != 44875 ]]; then
        printf 'Rigidity check failed: first Solidus416 candidate was k=%s, expected 44875.\n' "$first_k" >&2
        exit 1
    fi
    printf 'Solidus416 rigidity search confirmed the first hit at k=%s.\n' "$first_k"
    if ! "$skip_liquidus416"; then
        result_l=$("${search[@]}" --curve liquidus416 --prime "$n416" --start-k 1 --max-k 12918)
        first_kl=$("${python[@]}" -c 'import json, sys; print(json.load(sys.stdin)["k"])' <<< "$result_l")
        if [[ "$first_kl" != 12918 ]]; then
            printf 'Rigidity check failed: first Liquidus416 candidate was k_L=%s, expected 12918.\n' "$first_kl" >&2
            exit 1
        fi
        printf 'Liquidus416 rigidity search confirmed the first hit at k_L=%s.\n' "$first_kl"
    fi
fi
