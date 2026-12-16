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


From Stdlib Require Import Bool List RelationClasses.

(** This file defines a number of typeclasses which are useful to build the
    terms of SMT (in particular arrays indexed by instances of these
    classes). *)


(** Types with a Boolean equality that reflects a decidable equivalence *)
Class EqbType T := {
  eqP : T -> T -> Prop;
  eqP_equiv :> Equivalence eqP;
  eqb : T -> T -> bool;
  eqb_spec : forall x y, eqb x y = true <-> eqP x y;
}.

Class EqbCongrType T := {
  eqbType :> EqbType T;
  eqP_congr : forall T' (C': EqbType T') (f: T -> T') a b,
    eqP a b -> eqP (f a) (f b);
}.

#[export] Existing Instance eqP_equiv.


(** Basic properties on types with Boolean equality *)
Section EqbTypeProp.
  Generalizable Variable T.
  Context `{ET : EqbType T}.

  Lemma eqb_refl x : eqb x x = true.
  Proof. apply eqb_spec. reflexivity. Qed.

  Lemma eqb_sym x y : eqb x y = true -> eqb y x = true.
  Proof. rewrite !eqb_spec. now intros; symmetry. Qed.

  Lemma eqb_trans x y z : eqb x y = true -> eqb y z = true -> eqb x z = true.
  Proof. rewrite !eqb_spec. now intros; transitivity y. Qed.

  Lemma eqb_spec_false x y : eqb x y = false <-> ~ eqP x y.
  Proof.
    split.
    - intros H1 H2. rewrite (proj2 (eqb_spec x y) H2) in H1. discriminate.
    - intro H. case_eq (eqb x y); auto. intro H1.
      exfalso. apply H. now apply eqb_spec.
  Qed.

  Lemma reflect_eqb x y : reflect (eqP x y) (eqb x y).
  Proof.
    case_eq (eqb x y); intro H; constructor.
    - now apply eqb_spec.
    - now apply eqb_spec_false.
  Qed.

  Lemma eqb_sym2 x y : eqb x y = eqb y x.
  Proof.
    case_eq (eqb x y); intro Hxy; case_eq (eqb y x); intro Hyx; auto.
    - exfalso. apply eqb_spec in Hxy. apply eqb_spec_false in Hyx.
      apply Hyx. now symmetry.
    - exfalso. apply eqb_spec_false in Hxy. apply eqb_spec in Hyx.
      apply Hxy. now symmetry.
  Qed.
End EqbTypeProp.


(** Class of inhabited types *)
Class Inhabited T := {
  default_value : T
}.

(** * CompDec: Merging all previous classes *)

Class CompDec T := {
  ty := T;              (* This is redundant for performance reasons *)
  Eqb :: EqbCongrType ty;
  Inh :: Inhabited ty
}.


Global Instance eqbtype_of_compdec {t} `{c: CompDec t} : (EqbType t) := c.(Eqb).
Global Instance inh_of_compdec {t} `{c: CompDec t} : (Inhabited t) := c.(Inh).

Definition type_compdec {ty:Type} (cd : CompDec ty) := ty.
Definition eqP_of_compdec {t} (c : CompDec t) : t -> t -> Prop := c.(Eqb).(eqP).
Definition eqb_of_compdec {t} (c : CompDec t) : t -> t -> bool := c.(Eqb).(eqb).

Lemma compdec_eq_eqb {T:Type} {c : CompDec T} : forall x y : T,
  c.(Eqb).(eqP) x y <-> eqb_of_compdec c x y = true.
Proof.
  intros x y. split.
  - apply (proj2 (@eqb_spec T c.(Eqb) x y)).
  - apply (proj1 (@eqb_spec T c.(Eqb) x y)).
Qed.

Record typ_compdec : Type := Typ_compdec {
  te_carrier : Type;
  te_compdec : CompDec te_carrier
}.


Section CompDec_from.

  Variable T : Type.

  Variable eqP' : T -> T -> Prop.
  Variable eqP'_equiv : Equivalence eqP'.

  Variable eqb' : T -> T -> bool.
  Variable eqb'_spec : forall x y, eqb' x y = true <-> eqP' x y.

  Variable eqP'_congr :
    forall T' (C': EqbType T') (f: T -> T') a b,
                  eqP' a b -> eqP (f a) (f b).

  Variable d : T.

  Program Instance CompDec_from : (CompDec T) := {|
    Eqb := {|
      eqbType := {|
        eqP := eqP';
        eqP_equiv := eqP'_equiv;
        eqb := eqb';
        eqb_spec := eqb'_spec;
      |};
      eqP_congr := eqP'_congr;
    |};
    Inh := {| default_value := d |}
  |}.

  Definition typ_compdec_from : typ_compdec :=
    Typ_compdec T CompDec_from.

End CompDec_from.


(* Register constants for OCaml access *)
Register typ_compdec as SMTCoq.utils.CompDec.typ_compdec.
Register Typ_compdec as SMTCoq.utils.CompDec.Typ_compdec.
Register te_carrier as SMTCoq.utils.CompDec.te_carrier.
Register te_compdec as SMTCoq.utils.CompDec.te_compdec.
Register eqb_of_compdec as SMTCoq.utils.CompDec.eqb_of_compdec.
Register CompDec as SMTCoq.utils.CompDec.CompDec.


(* Compatibility of CompDec with standard type constructions *)

Section list_EqbType.

  Generalizable Variable A.
  Context `{HA : EqbType A}.

  Fixpoint eqP_list (xs ys: list A) : Prop :=
    match xs, ys with
    | nil, nil => True
    | x :: xs, y :: ys => eqP x y /\ eqP_list xs ys
    | _, _ => False
    end.

  Lemma eqP_list_refl : Reflexive eqP_list.
  Proof. intros l. now induction l. Qed.

  Lemma eqP_list_sym : Symmetric eqP_list.
  Proof.
    intros l l' H. revert l' H.
    induction l as [|?? IH]; intros [|] H; simpl in *; auto.
    destruct H as [Hx Hl].
    now split; [symmetry | apply IH].
  Qed.

  Lemma eqP_list_trans : Transitive eqP_list.
  Proof.
    intros l.
    induction l as [|x xs IH];
      intros [|y ys] [|z zs] H1 H2; simpl in *; auto.
    { contradiction. }

    destruct H1 as [Hxy Hxs], H2 as [Hyz Hys].
    split.
    - apply (@Equivalence_Transitive A eqP eqP_equiv x y z Hxy Hyz).
    - apply (IH ys zs Hxs Hys).
  Qed.

  Lemma eqP_list_equiv : Equivalence eqP_list.
  Proof. split; [apply eqP_list_refl | apply eqP_list_sym | apply eqP_list_trans]. Qed.

  Fixpoint eqb_list (xs ys:list A) : bool :=
    match xs, ys with
    | nil, nil => true
    | x::xs, y::ys => eqb x y && eqb_list xs ys
    | _, _ => false
    end.

  Lemma eqb_list_spec : forall xs ys, eqb_list xs ys = true <-> eqP_list xs ys.
  Proof.
    induction xs as [| x xs IHxs]; intros [| y ys]; split; simpl; intro H; auto; try discriminate.
    - rewrite andb_true_iff in H. destruct H as [H1 H2].
      split; [now apply eqb_spec | now apply IHxs].
    - destruct H as [H1 H2]. rewrite andb_true_iff.
      split; [now apply eqb_spec | now apply IHxs].
  Qed.

  Global Instance list_eqbtype : EqbType (list A) :=
    {| eqP := eqP_list;
       eqP_equiv := eqP_list_equiv;
       eqb := eqb_list;
       eqb_spec := eqb_list_spec |}.

  Lemma eqP_list_congr (A' : Type) (C' : EqbType A') (f : list A -> A') (a b : list A) :
     eqP_list a b -> eqP (f a) (f b).
  Proof.
    generalize b.
    induction a as [| x xs IH ].
    { intros [| y ys ].
      - intros. reflexivity.
      - contradiction. }

    { intros [| y ys ].
      - contradiction.
      - simpl.
        intros [H1 H2].






intros. reflexivity.
    simpl.

    unfold eqP_list in Heq.
    rewrite Heq.
    reflexivity.
  Qed.

  Global Instance list_eqbcongrtype :

End list_EqbType.


Section list.

  Generalizable Variable A.
  Context `{HA : CompDec A}.

  Global Instance list_inh : Inhabited (list A) := Build_Inhabited _ nil.

  Global Instance list_compdec : CompDec (list A) := {|
    Eqb := list_eqbtype;
    Inh := list_inh
  |}.

End list.


Section prod_EqbType.

  Generalizable Variables A B.
  Context `{HA : EqbType A} `{HB : EqbType B}.

  Definition eqP_prod (x y:A * B) : Prop :=
    eqP (fst x) (fst y) /\ eqP (snd x) (snd y).

  Lemma eqP_prod_equiv : Equivalence eqP_prod.
  Proof.
    split.
    - intros [].
      split; reflexivity.
    - intros [] [] [].
      split; now symmetry.
    - intros [] [a2 b2] [] [] [].
      split; [now transitivity a2 | now transitivity b2].
  Qed.

  Definition eqb_prod (x y:A * B) : bool :=
    let (xa, xb) := x in
    let (ya, yb) := y in
    eqb xa ya && eqb xb yb.

  Lemma eqb_prod_spec : forall x y, eqb_prod x y = true <-> eqP_prod x y.
  Proof.
    intros [] []; simpl.
    split; rewrite andb_true_iff.
    - intros []. split; now apply eqb_spec.
    - intros []. split; now apply eqb_spec.
  Qed.

  Global Instance prod_eqbtype : EqbType (prod A B) :=
    {| eqP := eqP_prod;
       eqP_equiv := eqP_prod_equiv;
       eqb := eqb_prod;
       eqb_spec := eqb_prod_spec |}.

End prod_EqbType.


Section prod.

  Generalizable Variables A B.
  Context `{HA : CompDec A} `{HB : CompDec B}.

  Global Instance prod_inh : Inhabited (prod A B) :=
    Build_Inhabited _ (default_value, default_value).

  Global Instance prod_compdec : CompDec (prod A B) := {|
    Eqb := prod_eqbtype;
    Inh := prod_inh
  |}.

End prod.


Section option_EqbType.

  Generalizable Variable A.
  Context `{HA : EqbType A}.

  Definition eqP_option (x y : option A) : Prop :=
    match x, y with
    | Some a, Some b => eqP a b
    | None, None => True
    | _, _ => False
    end.

  Lemma eqP_option_equiv : Equivalence eqP_option.
  Proof.
    split.
    - intros [|]; simpl; reflexivity.
    - intros [|] [|]; simpl in *; auto; now symmetry.
    - intros [|] [b |] [|]; simpl in *; try contradiction; auto.
      now transitivity b.
  Qed.

  Definition eqb_option (x y : option A) : bool :=
    match x, y with
    | Some a, Some b => eqb a b
    | None, None => true
    | _, _ => false
    end.

  Lemma eqb_option_spec : forall x y, eqb_option x y = true <-> eqP_option x y.
  Proof.
    intros [|] [|]; simpl; split; intros ?; auto.
    - now apply eqb_spec.
    - now apply eqb_spec.
    - discriminate.
    - discriminate.
  Qed.

  Global Instance option_eqbtype : EqbType (option A) :=
    {| eqP := eqP_option;
       eqP_equiv := eqP_option_equiv;
       eqb := eqb_option;
       eqb_spec := eqb_option_spec |}.

End option_EqbType.


Section option.

  Generalizable Variable A.
  Context `{HA : CompDec A}.

  Global Instance option_inh : Inhabited (option A) := Build_Inhabited _ None.

  Global Instance option_compdec : CompDec (option A) := {|
    Eqb := option_eqbtype;
    Inh := option_inh
  |}.

End option.
