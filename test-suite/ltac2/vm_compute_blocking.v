Require Import Corelib.Force TestSuite.vm_force_defs Ltac2.Ltac2.

Ltac2 assert_same (actual : constr) (expected : constr) :=
  Control.assert_true (Constr.equal actual expected).

(* Both strategies can evaluate the same cached constant in either order. *)
Ltac2 Eval
  let full := eval vm_compute in vm_saved_alias in
  assert_same full '(__block nat 2);
  let blocked := eval vm_compute_blocking in vm_saved_alias in
  assert_same blocked '(__block nat (1 + 1));
  let full := Std.eval_vm None 'vm_saved_alias in
  assert_same full '(__block nat 2);
  let blocked := Std.eval_vm_blocking None 'vm_saved_alias in
  assert_same blocked '(__block nat (1 + 1)).

Ltac2 Eval
  let blocked := Std.eval (Std.Red.vm_blocking None) 'vm_saved_nested in
  assert_same blocked '(__block _ (__block nat (1 + 1)));
  let full := eval vm_compute in vm_saved_nested in
  assert_same full '(__block _ (__block nat 2)).

Ltac2 Eval
  let blocked := eval vm_compute_blocking in
    (__block nat (1 + __unblock (__block nat (2 + 2)))) in
  assert_same blocked '(__block nat (1 + (2 + 2)));
  let forced := eval vm_compute_blocking in
    (__run nat nat vm_saved_alias (fun x => x)) in
  assert_same forced '2.

Goal vm_saved_alias = __block nat (1 + 1).
Proof.
  vm_compute_blocking.
  assert_same (Control.goal ()) '(__block nat (1 + 1) = __block nat (1 + 1)).
  reflexivity.
Qed.

(* The tactic must leave the blocking VM cast in the proof term. *)
Ltac2 Eval
  let proof := '(ltac2:(vm_compute_blocking; reflexivity)
    : vm_saved_alias = __block nat (1 + 1)) in
  let rec has_blocking_cast c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Cast body k _ =>
      if Constr.Cast.equal k Constr.Cast.vm_blocking then true
      else has_blocking_cast body
    | _ => false
    end in
  Control.assert_true (has_blocking_cast proof).

(* Exercise both explicit syntax and kernel checking, including rejection of a
   bad cast inserted without going through the elaborator. *)
Definition explicit_vm_blocking_cast : vm_saved_alias = __block nat (1 + 1) :=
  (eq_refl (__block nat (1 + 1)) <:: vm_saved_alias = __block nat (1 + 1)).

Goal vm_saved_alias = __block nat 3.
Proof.
  let proof := Constr.Unsafe.make (Constr.Unsafe.Cast
    '(eq_refl vm_saved_alias) Constr.Cast.vm_blocking (Control.goal ())) in
  Std.exact_no_check proof.
  Fail Qed.
Abort.

Definition vm_blocking_fun (_ : nat) := vm_saved_alias.

Goal vm_blocking_fun 0 = vm_blocking_fun 0.
Proof.
  vm_compute_blocking vm_blocking_fun at 1.
  assert_same (Control.goal ()) '(__block nat (1 + 1) = vm_blocking_fun 0).
  reflexivity.
Qed.

Goal vm_blocking_fun 0 = vm_blocking_fun 0 -> True.
Proof.
  intros H.
  vm_compute_blocking vm_blocking_fun in H at 1.
  assert_same (Constr.type (Control.hyp @H)) '(__block nat (1 + 1) = vm_blocking_fun 0).
  constructor.
Qed.
