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
From SMTCoq.utils Require Import CompDec.

Import ListNotations.
Set Implicit Arguments.

Section FArray.

  Context {key elt : Type}.
  Context `{key_eqb : EqbType key} `{elt_eqb : EqbType elt}.
  Context `{key_inh : Inhabited key} `{elt_inh : Inhabited elt}.

  Definition farray := list (key * elt).


  Definition empty : farray := [].

  Fixpoint find (a : farray) (i : key) : option elt :=
    match a with
    | [] => None
    | (k, v) :: a' => if eqb i k then Some v else find a' i
    end.

  Fixpoint remove (a : farray) (i : key) : farray :=
    match a with
    | [] => []
    | (k, v) :: a' => if eqb i k then remove a' i else (k, v) :: remove a' i
    end.

  Definition store (a : farray) (i : key) (v : elt) : farray :=
    (i, v) :: remove a i.

  Definition select (a : farray) (i : key) : elt :=
    match find a i with
    | Some v => v
    | None => default_value
    end.

  Definition eqP_farray (a b : farray) : Prop :=
    forall i, eqP (select a i) (select b i).

  Definition equal (a b : farray) : bool :=
    forallb (fun i => eqb (select a i) (select b i)) (map fst a ++ map fst b).

  Global Instance eqP_farray_equiv : Equivalence eqP_farray.
  Proof.
    split.
    - intros ??; apply Equivalence_Reflexive.
    - intros ?? H ?; apply Equivalence_Symmetric; apply H.
    - intros ??? Hxy Hyz ?.
      eapply Equivalence_Transitive; [ apply Hxy | apply Hyz ].
  Qed.

  Fixpoint diff_get_first_key (kl : list key) (a b : farray) : option key :=
    match kl with
    | [] => None
    | k :: ks => if eqb (select a k) (select b k) then diff_get_first_key ks a b else Some k
    end.

  Definition diff (a b : farray) : key :=
    match diff_get_first_key (map fst a ++ map fst b) a b with
    | Some k => k
    | None => default_value
    end.


  Lemma find_equiv_key a i j :
    eqP i j -> find a i = find a j.
  Proof.
    induction a as [| [k v]]; [ reflexivity |].
    intros Hij; simpl.

    destruct (eqb i k) eqn:Heqi, (eqb j k) eqn:Heqj; auto.
    - exfalso.
      apply (proj1 (eqb_spec_false j k) Heqj).
      eapply Equivalence_Transitive.
      + apply Equivalence_Symmetric, Hij.
      + now apply eqb_spec.

    - exfalso.
      apply (proj1 (eqb_spec_false i k) Heqi).
      eapply Equivalence_Transitive.
      + apply Hij.
      + now apply eqb_spec.
  Qed.

  Lemma read_over_same_write a i j v :
    eqP i j -> select (store a i v) j = v.
  Proof.
    intros H; unfold select.

    rewrite (find_equiv_key (store a i v) j i).
    2: { now apply Equivalence_Symmetric. }

    simpl.
    rewrite eqb_refl.
    reflexivity.
  Qed.

  Lemma read_over_write a i v :
    select (store a i v) i = v.
  Proof.
    apply read_over_same_write.
    reflexivity.
  Qed.

  Lemma read_over_other_write a i j v :
    ~ eqP i j -> select (store a i v) j = select a j.
  Admitted.


  (* equal_iff_eq *)

  Lemma select_equiv_key a i j :
    eqP i j -> select a i = select a j.
  Proof.
    intros H. unfold select.
    rewrite (find_equiv_key a i j H).
    reflexivity.
  Qed.

  Lemma find_some_key a i v :
    find a i = Some v ->
      exists k, List.In k (map fst a) /\ eqP i k.
  Proof.
    induction a as [|[k v'] a IH].
    { discriminate. }

    intros H; simpl in H.
    destruct (eqb i k) eqn:E.
    - inversion H; subst.
      exists k; split; [now left | now apply eqb_spec].
    - destruct (IH H) as [k' [Hin Heq]].
      exists k'; split; [now right | exact Heq].
  Qed.

  Lemma select_not_default_key a i :
    ~ eqP (select a i) default_value ->
      exists k, List.In k (map fst a) /\ eqP i k.
  Proof.
    intros H. unfold select in H.
    destruct (find a i) as [v |] eqn:E.
    - now apply find_some_key in E.
    - exfalso. apply H. reflexivity.
  Qed.

  Lemma keys_imply_eqP_of_key a b i k :
    eqP i k ->
    List.In k (map fst a ++ map fst b) ->
    (forall k, List.In k (map fst a ++ map fst b) -> eqP (select a k) (select b k)) ->
    eqP (select a i) (select b i).
  Proof.
    intros Hik Hink Hkeys.
    specialize (Hkeys k Hink).
    now rewrite (select_equiv_key a i k Hik), (select_equiv_key b i k Hik).
  Qed.

  Lemma keys_imply_eqP_left a b i :
    ~ eqP (select a i) default_value ->
    (forall k, List.In k (map fst a ++ map fst b) -> eqP (select a k) (select b k)) ->
    eqP (select a i) (select b i).
  Proof.
    intros Hdef Hkeys.
    destruct (select_not_default_key a i Hdef) as [k [Hin Hik]].
    eapply keys_imply_eqP_of_key; [ exact Hik | | exact Hkeys ].
    apply in_or_app; left; exact Hin.
  Qed.

  Lemma keys_imply_eqP_right a b i :
    ~ eqP (select b i) default_value ->
    (forall k, List.In k (map fst a ++ map fst b) -> eqP (select a k) (select b k)) ->
    eqP (select a i) (select b i).
  Proof.
    intros Hdef Hkeys.
    destruct (select_not_default_key b i Hdef) as [k [Hin Hik]].
    eapply keys_imply_eqP_of_key; [ exact Hik | | exact Hkeys ].
    apply in_or_app; right; exact Hin.
  Qed.

  Lemma keys_imply_eqP : forall a b,
    (forall k, 
      List.In k (map fst a ++ map fst b) ->
      eqP (select a k) (select b k)) ->
    eqP_farray a b.
  Proof.
    intros a b Hkeys i.
    destruct (eqb (select a i) default_value) eqn:Ha.
    - apply eqb_spec in Ha.
      destruct (eqb (select b i) default_value) eqn:Hb.
      + apply eqb_spec in Hb.
        eapply Equivalence_Transitive; [ exact Ha | ].
        apply Equivalence_Symmetric; exact Hb.
      + apply keys_imply_eqP_right.
        * exact (proj1 (eqb_spec_false (select b i) default_value) Hb).
        * exact Hkeys.
    - apply keys_imply_eqP_left.
      + exact (proj1 (eqb_spec_false (select a i) default_value) Ha).
      + exact Hkeys.
  Qed.

  Lemma equal_iff_eq a b :
    equal a b = true <-> eqP_farray a b.
  Proof.
    unfold equal; rewrite forallb_forall.
    split.
    - intros H; apply keys_imply_eqP.
      intros; apply eqb_spec.
      now apply H.
    - intros H ??.
      rewrite eqb_spec.
      apply H.
  Qed.

  Lemma select_at_diff a b :
    ~ eqP_farray a b -> ~ eqP (select a (diff a b)) (select b (diff a b)).
  Proof.
  Admitted.

End FArray.

Arguments farray key elt : clear implicits.
Arguments select {_} {_} {_} {_} _ _.
Arguments store {_} {_} {_} _ _ _.
Arguments diff {_} {_} {_} {_} {_} {_} _ _.
Arguments equal {_} {_} {_} {_} {_} _ _.
Arguments read_over_same_write {_} {_} {_} {_} _ _ _ _ _.
Arguments read_over_write {_} {_} {_} {_} _ _ _.
Arguments read_over_other_write {_} {_} {_} {_} _ _ _ _ _.

Declare Scope farray_scope.
Notation "a '[' i ']'" := (select a i) (at level 1) : farray_scope.
Notation "a '[' i '<-' v ']'" := (store a i v) (at level 1) : farray_scope.

(* Register constants for OCaml access *)
Register FArray.farray as SMTCoq.structures.FArray.farray.
Register FArray.select as SMTCoq.structures.FArray.select.
Register FArray.store as SMTCoq.structures.FArray.store.
Register FArray.diff as SMTCoq.structures.FArray.diff.
Register FArray.equal as SMTCoq.structures.FArray.equal.
