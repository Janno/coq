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

Fixpoint slow (n : nat) : nat :=
  match n with
  | O => 1
  | S n => slow n * slow n
  end.

(* Reduce the argument in the VM, but leave the identical block bodies alone. *)
Fixpoint ack (n m : nat) : nat :=
  match n with
  | O => S m
  | S n => let fix go m :=
             match m with O => ack n 1 | S m => ack n (go m) end
           in go m
  end.

Timeout 5 Definition selective :=
  (eq_refl (__block nat (ack 5 3)) <::
   (__block nat (ack (__unblock (let n := slow 20 + 4 in __block nat n)) 3)) =
   __block nat (ack 5 3)).
EOF

rocq c -q BlockingCast.v
# This event is emitted by the kernel when it compares the readback results.
grep -q '"vm_blocking_conv_residuals"' blocking.json
rocq check -silent -Q . '' -norec BlockingCast
