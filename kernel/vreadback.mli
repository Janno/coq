(** Typed readback of VM values. *)

type context = {
  evars : CClosure.evar_handler;
  (** Number of captured hypotheses and the type abstracted over them (in
      VM argument order). Only called when reading back an unresolved evar. *)
  evar_type : Evar.t -> int * Constr.types;
  return_is_relevant : Environ.env -> Sorts.relevance -> bool;
}

val readback : normalize_params:bool -> reduce_blocks:bool -> Environ.env -> context ->
  Vmvalues.values -> Constr.types -> Constr.constr

(** Evaluate and read back a type without forcing blocked bodies. Returns
    [None] when VM compilation or readback cannot handle the input. *)
val try_blocking_type : Environ.env -> context -> Constr.types -> Constr.types option
