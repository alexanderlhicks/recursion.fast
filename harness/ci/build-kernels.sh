#!/usr/bin/env bash
# Builds the pinned proof checkers of the certificate job (CI; scripts/tools.env has the pins):
# leanprover/comparator at d03acab with its lean4export (076e8e5, pinned by the comparator's
# manifest) and, with RF_NANODA=1, ammkrn/nanoda_lib at 3a24072. With --checked-export, build
# a separate comparator that can save the exact solution export after verification. Prints the environment lines
# (COMPARATOR_HOME, COMPARATOR_LEAN4EXPORT, COMPARATOR_NANODA) for $GITHUB_ENV. A checkout already
# at its pin with its binaries built is kept (the evaluation's `setup` job may restore an earlier
# core commit's); with --env-only nothing is built, and a missing binary is an error (the
# certificate job, after restoring the setup job's cache). The inner timeouts sum to 180 s (and
# 300 s more for nanoda), inside every caller's outer bound (240 s; 540 s with nanoda).
#
# Both are built with the organiser's Lean toolchain (this repository's `lean-toolchain`, v4.34.1):
# the pin d03acab names v4.34.0, and a lean4export built with another Lean than the one that wrote
# the oleans fails with "incompatible header".
#   harness/ci/build-kernels.sh [--env-only] [--checked-export] DIR >> "$GITHUB_ENV"
set -euo pipefail
ENV_ONLY=0
CHECKED_EXPORT=0
while [[ "${1:-}" == --* ]]; do
  case "$1" in
    --env-only) ENV_ONLY=1 ;;
    --checked-export) CHECKED_EXPORT=1 ;;
    *) echo "build-kernels: unknown option $1" >&2; exit 2 ;;
  esac
  shift
done
[[ $# == 1 ]] || { echo 'usage: build-kernels.sh [--env-only] [--checked-export] DIR' >&2; exit 2; }
D=$(mkdir -p "$1" && cd "$1" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
TOOLCHAIN=$HERE/../../lean-toolchain
PATCH=$HERE/comparator-checked-export.patch
COMPARATOR=$D/comparator
if [[ $CHECKED_EXPORT == 1 ]]; then
  COMPARATOR=$D/comparator-checked-export
fi
CMP=$COMPARATOR/.lake/build/bin/comparator
EXPORT=$COMPARATOR/.lake/packages/lean4export/.lake/build/bin/lean4export
STAMP=$COMPARATOR/.lake/checked-export.sha256
NANODA=$D/nanoda_lib/target/release/nanoda_bin
at_pin() { [[ -d "$1/.git" && "$(git -C "$1" rev-parse --short=7 HEAD)" == "$2" ]]; }
comparator_at_pin() { at_pin "$COMPARATOR" d03acab && cmp -s "$TOOLCHAIN" "$COMPARATOR/lean-toolchain"; }
has_export_patch() { git -C "$COMPARATOR" apply --reverse --check "$PATCH" 2>/dev/null; }
checker_digests() { sha256sum <"$PATCH" && sha256sum <"$TOOLCHAIN" && sha256sum <"$CMP" && sha256sum <"$EXPORT"; }
comparator_ready() {
  comparator_at_pin && [[ -x "$CMP" && -x "$EXPORT" ]] || return 1
  [[ $CHECKED_EXPORT == 0 ]] || { has_export_patch && [[ -f "$STAMP" ]] && cmp -s <(checker_digests) "$STAMP"; }
}
if ! comparator_ready; then
  [[ $ENV_ONLY == 0 ]] || { echo "build-kernels: the comparator is not built in $COMPARATOR" >&2; exit 1; }
  {
    if ! comparator_at_pin; then
      rm -rf "$COMPARATOR"
      git -c advice.detachedHead=false clone -q https://github.com/leanprover/comparator "$COMPARATOR"
      git -C "$COMPARATOR" checkout -q d03acab
      cp "$TOOLCHAIN" "$COMPARATOR/lean-toolchain"
    fi
    if [[ $CHECKED_EXPORT == 1 ]]; then
      rm -f "$STAMP" "$CMP"
      if ! has_export_patch; then
        git -C "$COMPARATOR" apply "$PATCH"
      fi
    fi
    (cd "$COMPARATOR" && timeout 120 lake build && timeout 60 lake build lean4export)
    if [[ $CHECKED_EXPORT == 1 ]]; then
      checker_digests > "$STAMP.tmp"
      mv "$STAMP.tmp" "$STAMP"
    fi
  } >&2
fi
echo "COMPARATOR_HOME=$COMPARATOR"
echo "COMPARATOR_LEAN4EXPORT=$EXPORT"
if [[ "${RF_NANODA:-0}" == 1 ]]; then
  if ! { at_pin "$D/nanoda_lib" 3a24072 && [[ -x "$NANODA" ]]; }; then
    [[ $ENV_ONLY == 0 ]] || { echo "build-kernels: nanoda is not built in $D" >&2; exit 1; }
    {
      rm -rf "$D/nanoda_lib"
      git clone -q https://github.com/ammkrn/nanoda_lib "$D/nanoda_lib"
      git -C "$D/nanoda_lib" checkout -q 3a24072
      (cd "$D/nanoda_lib" && timeout 300 cargo build --release)
    } >&2
  fi
  echo "COMPARATOR_NANODA=$NANODA"
fi
