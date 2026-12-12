#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

for tool in pandoc; do
    command -v "$tool" >/dev/null 2>&1 || {
        printf 'Required tool unavailable: %s\n' "$tool" >&2
        exit 1
    }
done

browser=""
for candidate in chromium chromium-browser google-chrome; do
    if command -v "$candidate" >/dev/null 2>&1; then
        browser="$candidate"
        break
    fi
done
if [[ -z "$browser" ]]; then
    printf 'Required browser unavailable: install chromium or google-chrome.\n' >&2
    exit 1
fi

tmp="$(mktemp --suffix=.html)"
trap 'rm -f "$tmp"' EXIT

pandoc solidus416.md \
    --standalone \
    --math-method=mathml \
    --metadata pagetitle="Solidus416: A 416-Bit Goldilocks Elliptic-Curve Suite" \
    -c "$PWD/paper.css" \
    -o "$tmp"

"$browser" \
    --headless=new \
    --disable-gpu \
    --no-pdf-header-footer \
    --print-to-pdf="$PWD/solidus416.pdf" \
    "file://$tmp"
