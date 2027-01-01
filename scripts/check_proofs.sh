#!/usr/bin/env bash
# Check the machine-verified proofs in lean/ (free; about 2 minutes on 4 cores and 9 GB of disk).
# Needs `lake` (Lean 4). If it is missing, install it from https://lean-lang.org/install/ (no account needed);
# the right version (lean/lean-toolchain) is then fetched automatically.
set -euo pipefail
cd "$(dirname "$0")/../lean"
command -v lake >/dev/null || { echo "Lean is not installed: see https://lean-lang.org/install/"; exit 1; }
# prebuilt Mathlib, so nothing large is compiled here
lake exe cache get >/dev/null 2>&1 || { echo "FAILED: could not download the prebuilt Mathlib (network or disk?)"; exit 1; }
lake build --quiet 2>&1 | grep -v "module system\|^warning: PacingLaw/Roc.lean: imports\|^⚠" || true
lake build --quiet >/dev/null 2>&1 || { echo "FAILED: a proof does not compile"; exit 1; }
out=$(lake env lean Check.lean)        # lists the axioms behind every result
echo "$out"
total=$(grep -c "^#print axioms" Check.lean)
good=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" <<<"$out" || true)
[ "$good" = "$total" ] || { echo "FAILED: $good of $total results rest only on the standard axioms"; exit 1; }
echo "OK: all $total results checked; no unproved assumptions."
