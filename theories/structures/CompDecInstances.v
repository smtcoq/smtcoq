(**************************************************************************)
(*                                                                        *)
(*     SMTCoq                                                             *)
(*     Copyright (C) 2011 - 2026                                          *)
(*                                                                        *)
(*     See file "AUTHORS" for the list of authors                         *)
(*                                                                        *)
(*   This file is distributed under the terms of the CeCILL-C licence     *)
(*                                                                        *)
(**************************************************************************)


From Stdlib Require Import Bool BinPos ZArith Uint63 RelationClasses.
From SMTCoq.utils Require Export Misc CompDec.
From SMTCoq.structures Require Import BVList FArray.

Definition eqbType_of_eq {A : Type}
  (b : A -> A -> bool)
  (b_spec : forall x y, b x y = true <-> x = y) : EqbType A :=
{|
  eqP := eq;
  eqP_equiv := eq_equivalence;
  eqb := b;
  eqb_spec := b_spec
|}.

Definition eqbCongrType_of_eq {A: Type}
  (b : A -> A -> bool)
  (b_spec : forall x y, b x y = true <-> x = y) : EqbCongrType A :=
{|
  eqbType := eqbType_of_eq b b_spec;
  eqP_leibniz := fun x y (Heq: eq x y) => Heq
|}.


Section Unit.
  Let unit_eqb: unit -> unit -> bool := fun _ _ => true.
  Lemma unit_eqb_spec x y : unit_eqb x y = true <-> x = y.
  Proof.
    destruct x, y.
    split; reflexivity.
  Qed.

  Global Instance unit_eqbtype : EqbType unit := eqbType_of_eq unit_eqb unit_eqb_spec.
  Global Instance unit_inh : Inhabited unit := {| default_value := tt |}.
  Global Instance unit_compdec : CompDec unit := {| Eqb := unit_eqbtype; Inh := unit_inh |}.

  Definition unit_typ_compdec :=
    Typ_compdec unit unit_compdec
      (IsCongruent unit unit_compdec (fun _ _ Heq => Heq)).
End Unit.

Section Bool.
  Global Instance bool_eqbtype : EqbType bool := eqbType_of_eq Bool.eqb eqb_true_iff.
  Global Instance bool_inh : Inhabited bool := {| default_value := false |}.
  Global Instance bool_compdec : CompDec bool := {| Eqb := bool_eqbtype; Inh := bool_inh |}.

  Definition bool_typ_compdec :=
    Typ_compdec bool bool_compdec
      (IsCongruent bool bool_compdec (fun _ _ Heq => Heq)).
End Bool.

Section Z.
  Global Instance Z_eqbtype : EqbType Z := eqbType_of_eq Z.eqb Z.eqb_eq.
  Global Instance Z_inh : Inhabited Z := {| default_value := 0%Z |}.
  Global Instance Z_compdec : CompDec Z := {| Eqb := Z_eqbtype; Inh := Z_inh |}.

  Definition Z_typ_compdec :=
    Typ_compdec Z Z_compdec
      (IsCongruent Z Z_compdec (fun _ _ Heq => Heq)).
End Z.

Section Nat.
  Global Instance Nat_eqbtype : EqbType nat := eqbType_of_eq Nat.eqb Nat.eqb_eq.
  Global Instance Nat_inh : Inhabited nat := {| default_value := 0%nat |}.
  Global Instance Nat_compdec : CompDec nat := {| Eqb := Nat_eqbtype; Inh := Nat_inh |}.

  Definition Nat_typ_compdec :=
    Typ_compdec nat Nat_compdec
      (IsCongruent nat Nat_compdec (fun _ _ Heq => Heq)).
End Nat.

Section Positive.
  Global Instance Positive_eqbtype : EqbType positive := eqbType_of_eq Pos.eqb Pos.eqb_eq.
  Global Instance Positive_inh : Inhabited positive := {| default_value := 1%positive |}.
  Global Instance Positive_compdec : CompDec positive := {| Eqb := Positive_eqbtype; Inh := Positive_inh |}.

  Definition Positive_typ_compdec :=
    Typ_compdec positive Positive_compdec
      (IsCongruent positive Positive_compdec (fun _ _ Heq => Heq)).
End Positive.

Section N.
  Global Instance N_eqbtype : EqbType N := eqbType_of_eq N.eqb N.eqb_eq.
  Global Instance N_inh : Inhabited N := {| default_value := 0%N |}.
  Global Instance N_compdec : CompDec N := {| Eqb := N_eqbtype; Inh := N_inh |}.

  Definition N_typ_compdec :=
    Typ_compdec N N_compdec
      (IsCongruent N N_compdec (fun _ _ Heq => Heq)).
End N.

Section BV.
  Import BITVECTOR_LIST.

  Global Instance BV_eqbtype n : EqbType (bitvector n) := eqbType_of_eq (@bv_eq n) (@bv_eq_reflect n).
  Global Instance BV_inh n : Inhabited (bitvector n) := {| default_value := zeros n |}.
  Global Instance BV_compdec n : CompDec (bitvector n) := {| Eqb := BV_eqbtype n; Inh := BV_inh n |}.

  Definition BV_typ_compdec (n:N) :=
    Typ_compdec (bitvector n) (BV_compdec n)
      (IsCongruent (bitvector n) (BV_compdec n) (fun _ _ Heq => Heq)).
End BV.

Section Uint63.
  Local Open Scope uint63_scope.
  Global Instance int63_eqbtype : EqbType int := eqbType_of_eq Uint63.eqb Uint63.eqb_spec.
  Global Instance int63_inh : Inhabited int := {| default_value := 0 |}.
  Global Instance int63_compdec : CompDec int := {| Eqb := int63_eqbtype; Inh := int63_inh |}.

  Definition int63_typ_compdec :=
    Typ_compdec int int63_compdec
      (IsCongruent int int63_compdec (fun _ _ Heq => Heq)).
End Uint63.

Section FArray.
  Context {key elt : Type}.
  Context `{key_compdec : CompDec key} `{elt_compdec : CompDec elt}.

  Global Instance FArray_eqbtype : EqbType (@FArray.farray key elt) := {|
    eqP := FArray.eqP_farray;
    eqP_equiv := FArray.eqP_farray_equiv;
    eqb := FArray.equal;
    eqb_spec := FArray.equal_iff_eq
  |}.

  Global Instance FArray_inh : Inhabited (@FArray.farray key elt) := {| default_value := FArray.empty |}.
  Global Instance FArray_compdec : CompDec (@FArray.farray key elt) := {| Eqb := FArray_eqbtype; Inh := FArray_inh |}.

  Definition FArray_typ_compdec :=
    Typ_compdec (@FArray.farray key elt) FArray_compdec
      (NotCongruent (@FArray.farray key elt) FArray_compdec).
End FArray.


(* Register constants for OCaml access *)
Register unit_typ_compdec as SMTCoq.structures.CompDecInstances.unit_typ_compdec.
Register bool_compdec as SMTCoq.structures.CompDecInstances.bool_compdec.
Register Z_compdec as SMTCoq.structures.CompDecInstances.Z_compdec.
Register Positive_compdec as SMTCoq.structures.CompDecInstances.Positive_compdec.
Register N_compdec as SMTCoq.structures.CompDecInstances.N_compdec.
Register BV_compdec as SMTCoq.structures.CompDecInstances.BV_compdec.
Register FArray_compdec as SMTCoq.structures.CompDecInstances.FArray_compdec.
