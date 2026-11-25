#!/usr/bin/env bash
set -eu
export PATH="$BIN:$PATH"

d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"

cat > BlockingCast.v <<'EOF'
Require Import Corelib.Force.
Definition saved := __block nat (1 + 1).

Lemma blocking_cast : saved = __block nat (1 + 1).
Proof.
  vm_compute_blocking.
  reflexivity.
Profile "blocking" Qed.
EOF

rocq c -q BlockingCast.v
# This event is emitted by the kernel only after validating both residuals.
grep -q '"vm_blocking_conv_residuals"' blocking.json
rocq check -silent -Q . '' -norec BlockingCast
