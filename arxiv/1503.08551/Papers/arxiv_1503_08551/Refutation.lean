module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cerna, Alexander Leitsch, "Analysis
   of Clause set Schema Aided by Automated Theorem Proving: A Case Study [Extended Paper]",
   arXiv:1503.08551v1, https://arxiv.org/abs/1503.08551v1. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_1503_08551.Resolution

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.ModelTheory.Term.Substitution

/-!
# Refutation of `C(n)` and Growth Rate Analysis

This module formalizes the core resolution refutation of Section 7 (`sec:refuteset`,
`main.tex:564-647`, Appendix `main.tex:700-771`) and the refutation growth-rate analysis of
Section 8.7 (`growthrate`, `main.tex:852-884`) of Cerna and Leitsch (`arXiv:1503.08551v1`):

1. The clause families `clauseC` (`c_b(k, j, z)`, `main.tex:564-570`) and `clauseCPrime`
   (`c'_b(k, j)`, `main.tex:580-587`), together with the intermediate base-clause family
   `clauseCBase` arising from the inductive derivation of Appendix Section 8.4 (`main.tex:700-735`).
2. Lemma `lem:lbase2` (`main.tex:588-594, 737-771`), Lemma `lem:l13` (`main.tex:612-637`) proved
   by well-founded recursion on `clauseOrdering n`, Theorem `thm:refofC` (`main.tex:639-647`)
   constructing an explicit resolution refutation `refutationOfC n` of `C(n)`, and the literal
   statement of Lemma `lem:lbase` (`main.tex:572-575`).
3. The recurrence `refutationRecurrence` (`a(0) = 1`, `a(n + 1) = (n + 1) * a(n) + 1`),
   Theorem (`main.tex:859-865`) proving `occ (clauseC5 n) (refutationOfC n) = a(n + 1)`, and
   Corollary (`main.tex:867-884`) establishing the closed form `a(n) = n! * ∑_{i=0}^n 1 / i!`.

## Main definitions

* `Papers.arxiv_1503_08551.clauseC`: the clause `c_b(k, j, z)` (`main.tex:564-570`).
* `Papers.arxiv_1503_08551.clauseCPrime`: the clause `c'_b(k, j)` (`main.tex:580-587`).
* `Papers.arxiv_1503_08551.refutationOfC`: explicit resolution refutation tree of `C(n)`.
* `Papers.arxiv_1503_08551.refutationRecurrence`: the recurrence `a(n + 1) = (n + 1) * a(n) + 1`.

## Main results

* `Papers.arxiv_1503_08551.lem_lbase2`: Lemma `lem:lbase2` (`main.tex:588-594`).
* `Papers.arxiv_1503_08551.lem_l13`: Lemma `lem:l13` (`main.tex:612-637`).
* `Papers.arxiv_1503_08551.thm_refofC`: Theorem `thm:refofC` (`main.tex:639-647`).
* `Papers.arxiv_1503_08551.lem_lbase`: Lemma `lem:lbase` (`main.tex:572-575`).
* `Papers.arxiv_1503_08551.occ_clauseC5_refutationOfC`: Growth-rate theorem (`main.tex:859-865`).
* `Papers.arxiv_1503_08551.refutationRecurrence_eq_factorial_sum_rat`,
  `Papers.arxiv_1503_08551.refutationRecurrence_eq_factorial_sum_real`: Closed-form corollary
  (`main.tex:867-884`).
-/

public section

namespace Papers.arxiv_1503_08551

open FirstOrder FirstOrder.Language

/-! ### Indexed Antecedent and Succedent Builders -/

/-- Totalized evaluation of a bijection `b : Equiv.Perm (Fin (n + 1))` on `ℕ`, returning
`(b i).val` for `i ≤ n` and `0` otherwise. -/
def bVal (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (i : ℕ) : ℕ :=
  if h : i ≤ n then (b ⟨i, by omega⟩).val else 0

theorem bVal_of_le {n : ℕ} (b : Equiv.Perm (Fin (n + 1))) {i : ℕ} (hi : i ≤ n) :
    bVal n b i = (b ⟨i, by omega⟩).val := by
  simp [bVal, hi]

theorem bVal_le (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (i : ℕ) : bVal n b i ≤ n := by
  unfold bVal
  split_ifs with h
  · have := (b ⟨i, by omega⟩).isLt
    omega
  · exact Nat.zero_le n

theorem bVal_inj {n : ℕ} {b : Equiv.Perm (Fin (n + 1))} {i₁ i₂ : ℕ}
    (h₁ : i₁ ≤ n) (h₂ : i₂ ≤ n) (heq : bVal n b i₁ = bVal n b i₂) : i₁ = i₂ := by
  rw [bVal_of_le b h₁, bVal_of_le b h₂] at heq
  have hfin : b ⟨i₁, by omega⟩ = b ⟨i₂, by omega⟩ := Fin.ext heq
  have := b.injective hfin
  exact congrArg Fin.val this

/-- Ordered list representation of the antecedent `⋀_{i=0}^k f(x_{i+1}) = b(i)`. -/
def antCPrimeList (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (k : ℕ) : List (AtomicFormula NiaVar) :=
  (List.range (k + 1)).map fun i ↦ eqAtom (fnTerm (xVar (i + 1))) (numTerm (bVal n b i))

/-- Multiset antecedent `⋀_{i=0}^k f(x_{i+1}) = b(i)` of `c'_b(k, j)` (`main.tex:585`). -/
def antCPrime (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (k : ℕ) : Multiset (AtomicFormula NiaVar) :=
  ↑(antCPrimeList n b k)

/-- Multiset succedent `⋁_{i=lo}^{hi} f(t) = b(i)`. -/
def sucRange (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (t : niaLang.Term NiaVar) (lo hi : ℕ) :
    Multiset (AtomicFormula NiaVar) :=
  (Finset.Icc lo hi).val.map fun i ↦ eqAtom (fnTerm t) (numTerm (bVal n b i))

private theorem antCPrime_zero (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) :
    antCPrime n b 0 = {eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0))} := by
  simp [antCPrime, antCPrimeList]

private theorem antCPrime_succ (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (k : ℕ) :
    antCPrime n b (k + 1) =
      eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1))) ::ₘ antCPrime n b k := by
  simp only [antCPrime, antCPrimeList, List.range_succ, List.map_append, List.map_singleton]
  rw [← Multiset.coe_add, add_comm]
  rfl

private theorem antCPrime_congr {n k : ℕ} {b₁ b₂ : Equiv.Perm (Fin (n + 1))}
    (h : ∀ i ≤ k, bVal n b₁ i = bVal n b₂ i) :
    antCPrime n b₁ k = antCPrime n b₂ k := by
  simp only [antCPrime, antCPrimeList]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [h i (by omega)]

private theorem antCPrime_subst_of_fix {n k : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    (σ : NiaVar → niaLang.Term NiaVar)
    (hσ : ∀ i ≤ k, σ (.x (i + 1)) = .var (.x (i + 1))) :
    (antCPrime n b k).map (·.subst σ) = antCPrime n b k := by
  simp only [antCPrime, antCPrimeList, Multiset.map_coe, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_def, eqAtom_subst, fnTerm_subst, numTerm_subst, xVar_subst,
    hσ i (by omega)]

private theorem not_mem_antCPrime_of_ne_var {n k : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    (t : niaLang.Term NiaVar) (c : ℕ) (ht : ∀ i ≤ k, t ≠ xVar (i + 1)) :
    eqAtom (fnTerm t) (numTerm c) ∉ antCPrime n b k := by
  simp only [antCPrime, antCPrimeList, Multiset.mem_coe, List.mem_map, List.mem_range]
  rintro ⟨i, hi, heq⟩
  have h1 := fnTerm_inj (eqAtom_inj heq).1
  exact ht i (by omega) h1.symm

private theorem sucRange_empty {n lo hi : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    (t : niaLang.Term NiaVar) (h : hi < lo) :
    sucRange n b t lo hi = 0 := by
  have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
  simp [sucRange, hempty]

private theorem sucRange_cons_left {n lo hi : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    (t : niaLang.Term NiaVar) (h : lo ≤ hi) :
    sucRange n b t lo hi =
      eqAtom (fnTerm t) (numTerm (bVal n b lo)) ::ₘ sucRange n b t (lo + 1) hi := by
  have hins : Finset.Icc lo hi = insert lo (Finset.Icc (lo + 1) hi) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : lo ∉ Finset.Icc (lo + 1) hi := by
    simp
  simp only [sucRange, hins, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons]

private theorem sucRange_cons_right {n lo hi : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    (t : niaLang.Term NiaVar) (h : lo ≤ hi + 1) :
    sucRange n b t lo (hi + 1) =
      eqAtom (fnTerm t) (numTerm (bVal n b (hi + 1))) ::ₘ sucRange n b t lo hi := by
  have hins : Finset.Icc lo (hi + 1) = insert (hi + 1) (Finset.Icc lo hi) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : hi + 1 ∉ Finset.Icc lo hi := by
    simp
  simp only [sucRange, hins, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons]

private theorem sucRange_subst {n lo hi : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    (t : niaLang.Term NiaVar) (σ : NiaVar → niaLang.Term NiaVar) :
    (sucRange n b t lo hi).map (·.subst σ) = sucRange n b (t.subst σ) lo hi := by
  simp only [sucRange, Multiset.map_map, Function.comp_def, eqAtom_subst, fnTerm_subst,
    numTerm_subst]

private theorem sucRange_eps {n lo hi : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    {t₁ t₂ : niaLang.Term NiaVar} (h : TermEpsEq t₁ t₂) :
    Multiset.Rel AtomEpsEq (sucRange n b t₁ lo hi) (sucRange n b t₂ lo hi) := by
  simp only [sucRange, Multiset.rel_map]
  exact Multiset.rel_refl_of_refl_on fun _ _ ↦ AtomEpsEq.eq h.congr_fn (.refl _)

private theorem not_mem_sucRange {n lo hi i₀ : ℕ} (b : Equiv.Perm (Fin (n + 1)))
    (t : niaLang.Term NiaVar) (hi₀ : i₀ ≤ n) (hhi : hi ≤ n) (hout : i₀ < lo ∨ hi < i₀) :
    eqAtom (fnTerm t) (numTerm (bVal n b i₀)) ∉ sucRange n b t lo hi := by
  simp only [sucRange, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
  rintro ⟨i, ⟨hilo, hihi⟩, heq⟩
  have hnum := numTerm_inj (eqAtom_inj heq).2
  have hi_eq := bVal_inj (by omega) hi₀ hnum
  omega

private theorem clauseC5_subst_eq_sucRange (n : ℕ) (b : Equiv.Perm (Fin (n + 1)))
    (t : niaLang.Term NiaVar) :
    (clauseC5 n).subst (fun _ ↦ t) = ⟨0, sucRange n b t 0 n⟩ := by
  rw [clauseC5_eq, Clause.subst_mk]
  congr 1
  simp only [Multiset.map_map, Function.comp_def, eqAtom_subst, fnTerm_subst, numTerm_subst,
    Term.subst]
  have hnodup₁ : ((Finset.univ : Finset (Fin (n + 1))).val.map fun i ↦
      eqAtom (fnTerm t) (numTerm i.val)).Nodup := by
    refine Multiset.Nodup.map (fun i₁ i₂ h ↦ ?_) (Finset.univ : Finset (Fin (n + 1))).nodup
    exact Fin.ext (numTerm_inj (eqAtom_inj h).2)
  have hnodup₂ : (sucRange n b t 0 n).Nodup := by
    unfold sucRange
    refine Multiset.Nodup.map_on (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (Finset.Icc 0 n).nodup
    simp only [Finset.mem_val, Finset.mem_Icc] at hi₁ hi₂
    exact bVal_inj hi₁.2 hi₂.2 (numTerm_inj (eqAtom_inj h).2)
  refine (Multiset.Nodup.ext hnodup₁ hnodup₂).mpr fun a ↦ ?_
  simp only [sucRange, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_Icc,
    Nat.zero_le]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨i, hi⟩ := b.surjective c
    exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, by rw [bVal_of_le b (Nat.lt_succ_iff.mp i.isLt), hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨b ⟨i, by omega⟩, by rw [bVal_of_le b hi]⟩

private def updateVar (v : NiaVar) (t : niaLang.Term NiaVar) : NiaVar → niaLang.Term NiaVar :=
  fun u ↦ if u = v then t else .var u

private theorem iterMaxTerm_xVar_subst_y (k : ℕ) (t : niaLang.Term NiaVar) :
    (iterMaxTerm k xVar (.var .y)).subst (updateVar .y t) = iterMaxTerm k xVar t := by
  rw [iterMaxTerm_subst]
  have hxs : (fun i ↦ (xVar i).subst (updateVar .y t)) = xVar := by
    funext i
    simp [updateVar]
  rw [hxs]
  simp [Term.subst, updateVar]

/-! ### Intermediate Base Clauses (Appendix Section 8.4, `main.tex:700-735`) -/

/-- The intermediate clause family derived in Appendix Section 8.4 (`main.tex:700-735`):
at `m = 0` (`k = -1`) it is `⊢ ⋁_{i=0}^n f(v) = b(i)`, and at `m = k + 1` (`0 ≤ k ≤ n`) it is
`⋀_{i=0}^k f(x_{i+1}) = b(i) ⊢ ⋁_{i=k+1}^n f(m(k + 1, x̄, v)) = b(i)`. -/
def clauseCBase (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) :
    ℕ → NiaVar → Clause NiaVar
  | 0, zv => ⟨0, sucRange n b (.var zv) 0 n⟩
  | k + 1, zv => ⟨antCPrime n b k, sucRange n b (iterMaxTerm (k + 1) xVar (.var zv)) (k + 1) n⟩

/-- Explicit resolution proof tree for `clauseCBase n b m zv` using clause `(C5)` exactly once. -/
def derivation_lbase_aux (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) :
    ∀ (m : ℕ), m ≤ n + 1 → ∀ (zv : NiaVar),
      ResProof (clauseSetC n) (clauseCBase n b m zv)
  | 0, _, zv =>
      (ResProof.subst (fun _ ↦ .var zv)
        (ResProof.axiom_ (clauseC5 n) (clauseC5_mem_clauseSetC n))).cast
        (by
          show Clause.subst (fun _ ↦ .var zv) (clauseC5 n) = clauseCBase n b 0 zv
          exact clauseC5_subst_eq_sucRange n b (.var zv))
  | 1, _, zv =>
      let M := iterMaxTerm 0 xVar (maxTerm (succTerm (xVar 1)) (.var zv))
      let P := eqAtom (fnTerm M) (numTerm (bVal n b 0))
      let d1_raw : ResProof (clauseSetC n) ⟨0, sucRange n b M 0 n⟩ :=
        (ResProof.subst (fun _ ↦ M)
          (ResProof.axiom_ (clauseC5 n) (clauseC5_mem_clauseSetC n))).cast
          (clauseC5_subst_eq_sucRange n b M)
      let d1 : ResProof (clauseSetC n) ⟨0, P ::ₘ sucRange n b M 1 n⟩ :=
        d1_raw.cast (by rw [sucRange_cons_left b M (Nat.zero_le n)])
      let d2_raw := derivation_cor_second n 0 (bVal n b 0) (bVal_le n b 0) (.var zv)
      let d2 : ResProof (clauseSetC n) ⟨P ::ₘ {eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0))},
          0⟩ :=
        d2_raw.cast (by
          congr 1
          change eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0)) ::ₘ P ::ₘ 0 =
            P ::ₘ eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0)) ::ₘ 0
          rw [Multiset.cons_swap])
      have hnot₁ : P ∉ (sucRange n b M 1 n).map (·.subst Term.var) := by
        simpa [Multiset.map_id', AtomicFormula.subst_var] using
          not_mem_sucRange (i₀ := 0) b M (Nat.zero_le n) (le_refl n) (Or.inl (by omega))
      have hnot₂ : P ∉
          (({eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0))} :
            Multiset (AtomicFormula NiaVar)).map (·.subst Term.var)) := by
        simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
        intro h
        exact iterMaxTerm_ne_xVar 0 xVar _ 1 (fnTerm_inj (eqAtom_inj h).1)
      let dres : ResProof (clauseSetC n) ⟨antCPrime n b 0, sucRange n b M 1 n⟩ :=
        (ResProof.res Term.var P P P (by simp) (by simp) hnot₁ hnot₂ d1 d2).cast (by
          simp [antCPrime_zero])
      have heps : ClauseEpsEq ⟨antCPrime n b 0, sucRange n b M 1 n⟩ (clauseCBase n b 1 zv) :=
        ClauseEpsEq.mk (Multiset.rel_refl_of_refl_on fun _ _ ↦ .refl _)
          (sucRange_eps b (termEpsEq_iterMax_succ 0 xVar (.var zv)).symm)
      ResProof.eps heps dres
  | k + 2, hm, zv =>
      let M := iterMaxTerm (k + 1) xVar (maxTerm (succTerm (xVar (k + 2))) (.var zv))
      let P := eqAtom (fnTerm M) (numTerm (bVal n b (k + 1)))
      let σ := updateVar .y (maxTerm (succTerm (xVar (k + 2))) (.var zv))
      let dIH : ResProof (clauseSetC n) (clauseCBase n b (k + 1) .y) :=
        derivation_lbase_aux n b (k + 1) (by omega) .y
      let d1_sub : ResProof (clauseSetC n) ⟨antCPrime n b k, sucRange n b M (k + 1) n⟩ :=
        (ResProof.subst σ dIH).cast (by
          rw [clauseCBase, Clause.subst_mk,
            antCPrime_subst_of_fix b σ (fun i _ ↦ by simp [σ, updateVar]),
            sucRange_subst, iterMaxTerm_xVar_subst_y])
      let d1 : ResProof (clauseSetC n) ⟨antCPrime n b k, P ::ₘ sucRange n b M (k + 2) n⟩ :=
        d1_sub.cast (by rw [sucRange_cons_left b M (by omega)])
      let d2_raw :=
        derivation_cor_second n (k + 1) (bVal n b (k + 1)) (bVal_le n b (k + 1)) (.var zv)
      let d2 : ResProof (clauseSetC n)
          ⟨P ::ₘ {eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1)))}, 0⟩ :=
        d2_raw.cast (by
          congr 1
          change eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1))) ::ₘ P ::ₘ 0 =
            P ::ₘ eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1))) ::ₘ 0
          rw [Multiset.cons_swap])
      have hnot₁ : P ∉ (sucRange n b M (k + 2) n).map (·.subst Term.var) := by
        simpa [Multiset.map_id', AtomicFormula.subst_var] using
          not_mem_sucRange (i₀ := k + 1) b M (by omega) (le_refl n) (Or.inl (by omega))
      have hnot₂ : P ∉
          (({eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1)))} :
            Multiset (AtomicFormula NiaVar)).map (·.subst Term.var)) := by
        simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
        intro h
        exact iterMaxTerm_ne_xVar (k + 1) xVar _ (k + 2) (fnTerm_inj (eqAtom_inj h).1)
      let dres : ResProof (clauseSetC n) ⟨antCPrime n b (k + 1), sucRange n b M (k + 2) n⟩ :=
        (ResProof.res Term.var P P P (by simp) (by simp) hnot₁ hnot₂ d1 d2).cast (by
          simp only [Multiset.map_id', AtomicFormula.subst_var, add_zero, antCPrime_succ]
          congr 1
          rw [add_comm, Multiset.singleton_add])
      have heps :
          ClauseEpsEq ⟨antCPrime n b (k + 1), sucRange n b M (k + 2) n⟩
            (clauseCBase n b (k + 2) zv) :=
        ClauseEpsEq.mk (Multiset.rel_refl_of_refl_on fun _ _ ↦ .refl _)
          (sucRange_eps b (termEpsEq_iterMax_succ (k + 1) xVar (.var zv)).symm)
      ResProof.eps heps dres

theorem occ_clauseC5_lbase_aux (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (m : ℕ) (hm : m ≤ n + 1)
    (zv : NiaVar) : occ (clauseC5 n) (derivation_lbase_aux n b m hm zv) = 1 := by
  induction m generalizing zv with
  | zero =>
    unfold derivation_lbase_aux
    rw [occ_cast, occ_subst, occ_axiom]
    simp
  | succ m ih =>
    cases m with
    | zero =>
      unfold derivation_lbase_aux
      rw [occ_eps, occ_cast, occ_res, occ_cast, occ_cast, occ_subst, occ_axiom, occ_cast,
        occ_clauseC5_cor_second]
      simp
    | succ k =>
      unfold derivation_lbase_aux
      rw [occ_eps, occ_cast, occ_res, occ_cast, occ_cast, occ_subst, ih (by omega) .y, occ_cast,
        occ_clauseC5_cor_second]

/-! ### Clauses `c'_b(k, j)` and Lemma `lem:lbase2` (`main.tex:580-594, 737-771`) -/

/-- The clause `c'_b(k, j)` of Definition (`main.tex:580-587`):
`⋀_{i=0}^k f(x_{i+1}) = b(i) ⊢ ⋁_{i=k+1}^j f(m(k, x̄, s(x_{k+1}))) = b(i)`. -/
def clauseCPrime (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (k j : ℕ) : Clause NiaVar :=
  ⟨antCPrime n b k,
    sucRange n b (iterMaxTerm k xVar (succTerm (xVar (k + 1)))) (k + 1) j⟩

/-- Explicit resolution proof tree for Lemma `lem:lbase2` (`main.tex:588-594, 737-771`), using
clause `(C5)` exactly once. -/
def derivation_lbase2 (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) :
    ∀ (k : ℕ), k ≤ n → ResProof (clauseSetC n) (clauseCPrime n b k n)
  | 0, _ =>
      let M := iterMaxTerm 0 xVar (succTerm (xVar 1))
      let P := eqAtom (fnTerm M) (numTerm (bVal n b 0))
      let d1_raw : ResProof (clauseSetC n) ⟨0, sucRange n b M 0 n⟩ :=
        (ResProof.subst (fun _ ↦ M)
          (ResProof.axiom_ (clauseC5 n) (clauseC5_mem_clauseSetC n))).cast
          (clauseC5_subst_eq_sucRange n b M)
      let d1 : ResProof (clauseSetC n) ⟨0, P ::ₘ sucRange n b M 1 n⟩ :=
        d1_raw.cast (by rw [sucRange_cons_left b M (Nat.zero_le n)])
      let d2_raw := derivation_cor_third n 0 (bVal n b 0) (bVal_le n b 0)
      let d2 : ResProof (clauseSetC n)
          ⟨P ::ₘ {eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0))}, 0⟩ :=
        d2_raw.cast (by
          congr 1
          change eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0)) ::ₘ P ::ₘ 0 =
            P ::ₘ eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0)) ::ₘ 0
          rw [Multiset.cons_swap])
      have hnot₁ : P ∉ (sucRange n b M 1 n).map (·.subst Term.var) := by
        simpa [Multiset.map_id', AtomicFormula.subst_var] using
          not_mem_sucRange (i₀ := 0) b M (Nat.zero_le n) (le_refl n) (Or.inl (by omega))
      have hnot₂ : P ∉
          (({eqAtom (fnTerm (xVar 1)) (numTerm (bVal n b 0))} :
            Multiset (AtomicFormula NiaVar)).map (·.subst Term.var)) := by
        simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
        intro h
        exact iterMaxTerm_ne_xVar 0 xVar _ 1 (fnTerm_inj (eqAtom_inj h).1)
      (ResProof.res Term.var P P P (by simp) (by simp) hnot₁ hnot₂ d1 d2).cast (by
        simp [clauseCPrime, antCPrime_zero, M])
  | k + 1, hk =>
      let M := iterMaxTerm (k + 1) xVar (succTerm (xVar (k + 2)))
      let P := eqAtom (fnTerm M) (numTerm (bVal n b (k + 1)))
      let σ := updateVar .y (succTerm (xVar (k + 2)))
      let dIH : ResProof (clauseSetC n) (clauseCBase n b (k + 1) .y) :=
        derivation_lbase_aux n b (k + 1) (by omega) .y
      let d1_sub : ResProof (clauseSetC n) ⟨antCPrime n b k, sucRange n b M (k + 1) n⟩ :=
        (ResProof.subst σ dIH).cast (by
          rw [clauseCBase, Clause.subst_mk,
            antCPrime_subst_of_fix b σ (fun i _ ↦ by simp [σ, updateVar]),
            sucRange_subst, iterMaxTerm_xVar_subst_y])
      let d1 : ResProof (clauseSetC n) ⟨antCPrime n b k, P ::ₘ sucRange n b M (k + 2) n⟩ :=
        d1_sub.cast (by rw [sucRange_cons_left b M (by omega)])
      let d2_raw := derivation_cor_third n (k + 1) (bVal n b (k + 1)) (bVal_le n b (k + 1))
      let d2 : ResProof (clauseSetC n)
          ⟨P ::ₘ {eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1)))}, 0⟩ :=
        d2_raw.cast (by
          congr 1
          change eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1))) ::ₘ P ::ₘ 0 =
            P ::ₘ eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1))) ::ₘ 0
          rw [Multiset.cons_swap])
      have hnot₁ : P ∉ (sucRange n b M (k + 2) n).map (·.subst Term.var) := by
        simpa [Multiset.map_id', AtomicFormula.subst_var] using
          not_mem_sucRange (i₀ := k + 1) b M (by omega) (le_refl n) (Or.inl (by omega))
      have hnot₂ : P ∉
          (({eqAtom (fnTerm (xVar (k + 2))) (numTerm (bVal n b (k + 1)))} :
            Multiset (AtomicFormula NiaVar)).map (·.subst Term.var)) := by
        simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
        intro h
        exact iterMaxTerm_ne_xVar (k + 1) xVar _ (k + 2) (fnTerm_inj (eqAtom_inj h).1)
      (ResProof.res Term.var P P P (by simp) (by simp) hnot₁ hnot₂ d1 d2).cast (by
        simp only [Multiset.map_id', AtomicFormula.subst_var, add_zero, clauseCPrime,
          antCPrime_succ, M]
        congr 1
        rw [add_comm, Multiset.singleton_add])

theorem occ_clauseC5_lbase2 (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (k : ℕ) (hk : k ≤ n) :
    occ (clauseC5 n) (derivation_lbase2 n b k hk) = 1 := by
  cases k with
  | zero =>
    unfold derivation_lbase2
    rw [occ_cast, occ_res, occ_cast, occ_cast, occ_subst, occ_axiom, occ_cast,
      occ_clauseC5_cor_third]
    simp
  | succ k =>
    unfold derivation_lbase2
    rw [occ_cast, occ_res, occ_cast, occ_cast, occ_subst, occ_clauseC5_lbase_aux, occ_cast,
      occ_clauseC5_cor_third]

/-- Lemma `lem:lbase2` (`main.tex:588-594`): for all `0 ≤ k ≤ n` and every bijection `b`,
`c'_b(k, n)` is derivable by resolution from `C(n)`. -/
theorem lem_lbase2 (n k : ℕ) (hk : k ≤ n) (b : Equiv.Perm (Fin (n + 1))) :
    Nonempty (ResProof (clauseSetC n) (clauseCPrime n b k n)) :=
  ⟨derivation_lbase2 n b k hk⟩

/-! ### Lemma `lem:l13` by Well-Founded Recursion on `clauseOrdering n` (`main.tex:612-637`) -/

private def swapPerm (n k j : ℕ) (hk : k + 1 ≤ n) (hj : j + 1 ≤ n)
    (b : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 1)) :=
  (Equiv.swap ⟨k + 1, by omega⟩ ⟨j + 1, by omega⟩).trans b

private theorem bVal_swapPerm_le {n k j i : ℕ} (hk : k + 1 ≤ n) (hj : j + 1 ≤ n)
    (b : Equiv.Perm (Fin (n + 1))) (hi : i ≤ k) (hkj : k ≤ j) :
    bVal n (swapPerm n k j hk hj b) i = bVal n b i := by
  rw [bVal_of_le _ (by omega), bVal_of_le _ (by omega)]
  simp only [swapPerm, Equiv.trans_apply]
  have hne1 : (⟨i, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have hne2 : (⟨i, by omega⟩ : Fin (n + 1)) ≠ ⟨j + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private theorem bVal_swapPerm_succ {n k j : ℕ} (hk : k + 1 ≤ n) (hj : j + 1 ≤ n)
    (b : Equiv.Perm (Fin (n + 1))) :
    bVal n (swapPerm n k j hk hj b) (k + 1) = bVal n b (j + 1) := by
  rw [bVal_of_le _ hk, bVal_of_le _ hj]
  simp [swapPerm]

private def l13Step (n : ℕ) (p : IndexPair n)
    (rec : ∀ q : IndexPair n, clauseOrdering n q p →
      ∀ b : Equiv.Perm (Fin (n + 1)), ResProof (clauseSetC n) (clauseCPrime n b q.fst q.snd))
    (b : Equiv.Perm (Fin (n + 1))) :
    ResProof (clauseSetC n) (clauseCPrime n b p.fst p.snd) :=
  if hjn : p.snd = n then
    (derivation_lbase2 n b p.fst (le_trans p.fst_le_snd p.snd_le)).cast (by rw [hjn])
  else
    have hlt : p.snd < n := lt_of_le_of_ne p.snd_le hjn
    have hk1 : p.fst + 1 ≤ n := by have := p.fst_le_snd; omega
    have hj1 : p.snd + 1 ≤ n := by omega
    let k := p.fst
    let j := p.snd
    let M := iterMaxTerm k xVar (succTerm (xVar (k + 1)))
    let P := eqAtom (fnTerm M) (numTerm (bVal n b (j + 1)))
    let q₁ : IndexPair n := ⟨k, j + 1, by have := p.fst_le_snd; omega, hj1⟩
    let q₂ : IndexPair n := ⟨k + 1, k + 1, le_refl _, hk1⟩
    let b' := swapPerm n k j hk1 hj1 b
    let dIH1 : ResProof (clauseSetC n) (clauseCPrime n b k (j + 1)) :=
      rec q₁ (clauseOrdering_step_right p.fst_le_snd hlt) b
    let dIH2 : ResProof (clauseSetC n) (clauseCPrime n b' (k + 1) (k + 1)) :=
      rec q₂ (clauseOrdering_step_diag p.fst_le_snd hlt) b'
    let d1 : ResProof (clauseSetC n) ⟨antCPrime n b k, P ::ₘ sucRange n b M (k + 1) j⟩ :=
      dIH1.cast (by
        simp only [clauseCPrime, M, P]
        congr 1
        exact sucRange_cons_right b M (by have := p.fst_le_snd; omega))
    let σ := updateVar (.x (k + 2)) M
    let d2_sub : ResProof (clauseSetC n) ⟨P ::ₘ antCPrime n b k, 0⟩ :=
      (ResProof.subst σ dIH2).cast (by
        rw [clauseCPrime, Clause.subst_mk, sucRange_empty b' _ (by omega), Multiset.map_zero,
          antCPrime_succ, Multiset.map_cons,
          antCPrime_congr (b₂ := b) (fun i hi ↦ bVal_swapPerm_le hk1 hj1 b hi p.fst_le_snd),
          antCPrime_subst_of_fix b σ (fun i hi ↦ by
            have hne : (NiaVar.x (i + 1) : NiaVar) ≠ .x (k + 2) := by
              intro h; cases h; omega
            simp [σ, updateVar, hne]),
          bVal_swapPerm_succ hk1 hj1 b]
        simp [P, σ, updateVar, k, j])
    have hnot₁ : P ∉ (sucRange n b M (k + 1) j).map (·.subst Term.var) := by
      simpa [Multiset.map_id', AtomicFormula.subst_var] using
        not_mem_sucRange (i₀ := j + 1) b M hj1 p.snd_le (Or.inr (Nat.lt_succ_self j))
    have hnot₂ : P ∉ (antCPrime n b k).map (·.subst Term.var) := by
      simpa [Multiset.map_id', AtomicFormula.subst_var] using
        not_mem_antCPrime_of_ne_var b M (bVal n b (j + 1))
          (fun i _ ↦ iterMaxTerm_ne_xVar k xVar _ (i + 1))
    let dres : ResProof (clauseSetC n)
        ⟨(antCPrimeList n b k : Multiset (AtomicFormula NiaVar)) +
          (antCPrimeList n b k : Multiset (AtomicFormula NiaVar)) + 0,
          sucRange n b M (k + 1) j⟩ :=
      (ResProof.res Term.var P P P (by simp) (by simp) hnot₁ hnot₂ d1 d2_sub).cast (by
        simp [antCPrime])
    (ResProof.contractLList (antCPrimeList n b k) dres).cast (by
      show Clause.mk (↑(antCPrimeList n b k) + 0) (sucRange n b M (k + 1) j) =
        clauseCPrime n b p.fst p.snd
      rw [add_zero]
      rfl)

/-- Explicit resolution proof tree for Lemma `lem:l13` (`main.tex:612-637`), built by
well-founded recursion on `(A_n, clauseOrdering n)`. -/
def derivation_l13 (n : ℕ) (p : IndexPair n) (b : Equiv.Perm (Fin (n + 1))) :
    ResProof (clauseSetC n) (clauseCPrime n b p.fst p.snd) :=
  (clauseOrdering_wellFounded n).fix (C := fun p ↦
    ∀ b : Equiv.Perm (Fin (n + 1)), ResProof (clauseSetC n) (clauseCPrime n b p.fst p.snd))
    (l13Step n) p b

/-- Lemma `lem:l13` (`main.tex:612-637`): for all `0 ≤ k ≤ j ≤ n` and every bijection `b`,
`c'_b(k, j)` is derivable by resolution from `C(n)`. -/
theorem lem_l13 (n k j : ℕ) (hkj : k ≤ j) (hjn : j ≤ n) (b : Equiv.Perm (Fin (n + 1))) :
    Nonempty (ResProof (clauseSetC n) (clauseCPrime n b k j)) :=
  ⟨derivation_l13 n ⟨k, j, hkj, hjn⟩ b⟩

/-! ### Growth-Rate Recurrence and Exact `Occ(C5, ·)` Count (`main.tex:852-884`) -/

/-- The growth-rate recurrence `a(0) = 1`, `a(n + 1) = (n + 1) * a(n) + 1` (`main.tex:860`). -/
def refutationRecurrence : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * refutationRecurrence n + 1

@[simp]
theorem refutationRecurrence_zero : refutationRecurrence 0 = 1 := by rfl

@[simp]
theorem refutationRecurrence_succ (n : ℕ) :
    refutationRecurrence (n + 1) = (n + 1) * refutationRecurrence n + 1 := by rfl

/-- Exact occurrence count of `(C5)` in `derivation_l13 n p b` for every `p ∈ A_n`. -/
theorem occ_clauseC5_l13 (n : ℕ) (p : IndexPair n) (b : Equiv.Perm (Fin (n + 1))) :
    occ (clauseC5 n) (derivation_l13 n p b) =
      1 + (n - p.snd) * refutationRecurrence (n - p.fst - 1) := by
  induction p using (clauseOrdering_wellFounded n).induction generalizing b with
  | h p ih =>
    unfold derivation_l13
    rw [WellFounded.fix_eq]
    unfold l13Step
    split_ifs with hjn
    · rw [occ_cast, occ_clauseC5_lbase2, hjn, Nat.sub_self, zero_mul, add_zero]
    · have hlt : p.snd < n := lt_of_le_of_ne p.snd_le hjn
      have hp1 : p.fst ≤ p.snd := p.fst_le_snd
      rw [occ_cast, occ_contractLList, occ_cast, occ_res, occ_cast, occ_cast, occ_subst]
      have h1 := ih ⟨p.fst, p.snd + 1, by omega, by omega⟩
        (clauseOrdering_step_right hp1 hlt) b
      have h2 := ih ⟨p.fst + 1, p.fst + 1, le_refl _, by omega⟩
        (clauseOrdering_step_diag hp1 hlt) (swapPerm n p.fst p.snd (by omega) (by omega) b)
      change occ (clauseC5 n) (derivation_l13 n ⟨p.fst, p.snd + 1, _, _⟩ b) +
          occ (clauseC5 n) (derivation_l13 n ⟨p.fst + 1, p.fst + 1, _, _⟩ _) = _
      rw [h1, h2]
      have hdiag :
          1 + (n - (p.fst + 1)) * refutationRecurrence (n - (p.fst + 1) - 1) =
            refutationRecurrence (n - p.fst - 1) := by
        have hsub : n - (p.fst + 1) = n - p.fst - 1 := by omega
        rw [hsub]
        cases hm : n - p.fst - 1 with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, refutationRecurrence_succ, add_comm]
      rw [hdiag]
      have hstep : n - p.snd = (n - (p.snd + 1)) + 1 := by omega
      rw [hstep, add_mul, one_mul, add_assoc]

/-- Specialization of `occ_clauseC5_l13` at `(0, 0)`: deriving `f(x_1) = b(0) ⊢` uses `(C5)`
exactly `refutationRecurrence n` times. -/
theorem occ_clauseC5_l13_zero (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) :
    occ (clauseC5 n) (derivation_l13 n ⟨0, 0, le_refl 0, Nat.zero_le n⟩ b) =
      refutationRecurrence n := by
  rw [occ_clauseC5_l13]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.sub_zero, Nat.add_sub_cancel, refutationRecurrence_succ, add_comm]

/-! ### Theorem `thm:refofC` (`main.tex:639-647`) and Growth-Rate Theorem (`main.tex:859-884`) -/

/-- Unit clause derivation `f(α) = i ⊢` from Lemma `lem:l13` at `(0, 0)`. -/
def derivation_unit_neg (n i : ℕ) (hi : i ≤ n) :
    ResProof (clauseSetC n) ⟨{eqAtom (fnTerm (.var .alpha)) (numTerm i)}, 0⟩ :=
  let b : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ ⟨i, by omega⟩
  let d0 : ResProof (clauseSetC n) (clauseCPrime n b 0 0) :=
    derivation_l13 n ⟨0, 0, le_refl 0, Nat.zero_le n⟩ b
  (ResProof.subst (fun _ ↦ .var .alpha) d0).cast (by
    rw [clauseCPrime, Clause.subst_mk, antCPrime_zero, sucRange_empty b _ (by omega),
      Multiset.map_zero, Multiset.map_singleton, eqAtom_subst, fnTerm_subst, numTerm_subst]
    have hb0 : bVal n b 0 = i := by
      rw [bVal_of_le b (Nat.zero_le n)]
      simp [b]
    simp [hb0])

theorem occ_clauseC5_unit_neg (n i : ℕ) (hi : i ≤ n) :
    occ (clauseC5 n) (derivation_unit_neg n i hi) = refutationRecurrence n := by
  unfold derivation_unit_neg
  rw [occ_cast, occ_subst, occ_clauseC5_l13_zero]

private def refutationPrefix (n : ℕ) :
    ∀ (m : ℕ), m ≤ n + 1 →
      ResProof (clauseSetC n) ⟨0, sucRange n 1 (.var .alpha) m n⟩
  | 0, _ =>
      (ResProof.subst (fun _ ↦ .var .alpha)
        (ResProof.axiom_ (clauseC5 n) (clauseC5_mem_clauseSetC n))).cast
        (clauseC5_subst_eq_sucRange n 1 (.var .alpha))
  | m + 1, hm =>
      let P := eqAtom (fnTerm (.var .alpha)) (numTerm (bVal n 1 m))
      let d1 : ResProof (clauseSetC n) ⟨0, P ::ₘ sucRange n 1 (.var .alpha) (m + 1) n⟩ :=
        (refutationPrefix n m (by omega)).cast
          (by rw [sucRange_cons_left 1 (.var .alpha) (by omega)])
      let d2 : ResProof (clauseSetC n) ⟨P ::ₘ 0, 0⟩ :=
        (derivation_unit_neg n (bVal n 1 m) (bVal_le n 1 m)).cast (by rfl)
      have hnot₁ : P ∉ (sucRange n 1 (.var .alpha) (m + 1) n).map (·.subst Term.var) := by
        simpa [Multiset.map_id', AtomicFormula.subst_var] using
          not_mem_sucRange (i₀ := m) 1 (.var .alpha) (by omega) (le_refl n) (Or.inl (by omega))
      (ResProof.res Term.var P P P (by simp) (by simp) hnot₁ (by simp) d1 d2).cast (by simp)

private theorem occ_clauseC5_refutationPrefix (n m : ℕ) (hm : m ≤ n + 1) :
    occ (clauseC5 n) (refutationPrefix n m hm) = 1 + m * refutationRecurrence n := by
  induction m with
  | zero =>
    unfold refutationPrefix
    rw [occ_cast, occ_subst, occ_axiom]
    simp
  | succ m ih =>
    unfold refutationPrefix
    rw [occ_cast, occ_res, occ_cast, ih (by omega), occ_cast, occ_clauseC5_unit_neg]
    rw [Nat.succ_mul, add_assoc]

/-- The explicit resolution refutation tree of Theorem `thm:refofC` (`main.tex:639-647`) deriving
the empty clause `⊢` from `C(n)`. -/
def refutationOfC (n : ℕ) : ResProof (clauseSetC n) Clause.empty :=
  (refutationPrefix n (n + 1) (le_refl _)).cast (by
    rw [sucRange_empty 1 (.var .alpha) (Nat.lt_succ_self n)]
    ext <;> simp)

/-- Theorem `thm:refofC` (`main.tex:639-647`): for every `n : ℕ`, the characteristic clause set
`C(n)` derives the empty clause `⊢` by resolution. -/
theorem thm_refofC (n : ℕ) : Nonempty (ResProof (clauseSetC n) Clause.empty) :=
  ⟨refutationOfC n⟩

/-- Semantic unsatisfiability of `C(n)` in every `ε_m`-structure, obtained by combining
`thm_refofC` with soundness of the resolution calculus (`ResProof.sound`). -/
theorem clauseSetC_unsat (n : ℕ) (M : Type*) [niaLang.Structure M] [IsEpsMaxStructure M] :
    ¬ (∀ c ∈ clauseSetC n, c.ValidIn M) := by
  intro hsat
  have hempty : Clause.empty.ValidIn M := ResProof.sound M hsat (refutationOfC n)
  rw [Clause.validIn_iff] at hempty
  let m₀ : M := FirstOrder.Language.Structure.funMap (L := niaLang) (NiaFunc.numeral 0) Fin.elim0
  obtain ⟨a, ha, _⟩ := hempty (fun _ ↦ m₀) (by simp)
  simp at ha

/-- Growth-Rate Theorem (Appendix Section 8.7, `main.tex:859-865`): in the resolution refutation
`refutationOfC n` of `C(n)` (codomain `{0, ..., n}` of size `n + 1`), the number of leaf uses of
clause `(C5)` equals `a(n + 1)`, where `a(0) = 1` and `a(k + 1) = (k + 1) * a(k) + 1`. -/
theorem occ_clauseC5_refutationOfC (n : ℕ) :
    occ (clauseC5 n) (refutationOfC n) = refutationRecurrence (n + 1) := by
  unfold refutationOfC
  rw [occ_cast, occ_clauseC5_refutationPrefix, refutationRecurrence_succ, add_comm]

/-- Concrete numerical checks matching `main.tex:453, 863`: `Occ(C5, r_0) = 2` (1-symbol range)
and `Occ(C5, r_3) = 65` (4-symbol range `{0, 1, 2, 3}`, denoted `C(4)` in Section 6). -/
theorem occ_clauseC5_refutationOfC_examples :
    occ (clauseC5 0) (refutationOfC 0) = 2 ∧
      occ (clauseC5 3) (refutationOfC 3) = 65 := by
  rw [occ_clauseC5_refutationOfC, occ_clauseC5_refutationOfC]
  decide

/-- Closed-form Corollary (Appendix Section 8.7, `main.tex:867-884`) over `ℚ`:
`a(n) = n! * ∑_{i=0}^{n} (1 / i!)`. -/
theorem refutationRecurrence_eq_factorial_sum_rat (n : ℕ) :
    (refutationRecurrence n : ℚ) =
      (n.factorial : ℚ) * ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / (i.factorial : ℚ) := by
  induction n with
  | zero =>
    simp [refutationRecurrence]
  | succ k ih =>
    rw [refutationRecurrence_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ih]
    rw [Finset.sum_range_succ (n := k + 1), mul_add, Nat.factorial_succ, Nat.cast_mul]
    have hfac : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul :
        (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)) *
          ((1 : ℚ) / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ))) = 1 := by
      rw [← Nat.cast_mul, ← Nat.factorial_succ]
      field_simp [hfac]
    rw [← mul_assoc, hmul]

/-- Closed-form Corollary (Appendix Section 8.7, `main.tex:867-884`) over `ℝ`:
`a(n) = n! * ∑_{i=0}^{n} (1 / i!)`. -/
theorem refutationRecurrence_eq_factorial_sum_real (n : ℕ) :
    (refutationRecurrence n : ℝ) =
      (n.factorial : ℝ) * ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i.factorial : ℝ) := by
  have hq := congrArg (Rat.castHom ℝ) (refutationRecurrence_eq_factorial_sum_rat n)
  rw [map_mul, map_sum] at hq
  simpa using hq

/-- Natural-number closed form `a(n) = ∑_{i=0}^{n} (n! / i!)` (`main.tex:883`). -/
theorem refutationRecurrence_eq_factorial_sum_nat (n : ℕ) :
    refutationRecurrence n = ∑ i ∈ Finset.range (n + 1), n.factorial / i.factorial := by
  induction n with
  | zero => simp [refutationRecurrence]
  | succ k ih =>
    rw [refutationRecurrence_succ, ih, Finset.mul_sum, Finset.sum_range_succ (n := k + 1),
      Nat.div_self (Nat.factorial_pos (k + 1))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]

/-! ### Literal Clauses `c_b(k, j, z)` and Lemma `lem:lbase` (`main.tex:564-578`) -/

/-- The literal clause `c_b(k, j, v)` of Definition (`main.tex:564-570`):
* `c_b(-1, -1, v) = ⊢`
* `c_b(-1, n, v) = ⊢ ⋁_{i=0}^n f(v) = i`
* For `0 ≤ k ≤ j ≤ n`: `⋀_{i=0}^k f(x_{b(i)}) = b(i) ⊢ ⋁_{i=k+1}^j f(m(n, x̄, v)) = b(i)`. -/
def clauseC (n : ℕ) (b : Equiv.Perm (Fin (n + 1))) (k j : ℤ) (zv : NiaVar) : Clause NiaVar :=
  if k = -1 ∧ j = -1 then
    Clause.empty
  else if k = -1 ∧ j = n then
    ⟨0, sucRange n 1 (.var zv) 0 n⟩
  else
    let ant : Multiset (AtomicFormula NiaVar) :=
      if k < 0 then 0
      else (Finset.Icc 0 k.toNat).val.map fun i ↦
        eqAtom (fnTerm (xVar (bVal n b i))) (numTerm (bVal n b i))
    let suc : Multiset (AtomicFormula NiaVar) :=
      if j < k + 1 then 0
      else sucRange n b (iterMaxTerm n xVar (.var zv)) (k + 1).toNat j.toNat
    ⟨ant, suc⟩

private theorem derivation_pair_neg_distinct {n a c : ℕ} (ha : a ≤ n) (hc : c ≤ n) (hne : a ≠ c)
    (t₁ t₂ : niaLang.Term NiaVar) :
    Nonempty (ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm t₁) (numTerm a), eqAtom (fnTerm t₂) (numTerm c)}, 0⟩) := by
  have h1le : 1 ≤ n := by omega
  let e1 : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ ⟨a, by omega⟩
  let posC : Fin (n + 1) := e1.symm ⟨c, by omega⟩
  have hposC_ne : posC ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
    intro h
    have hval : (⟨c, by omega⟩ : Fin (n + 1)) = e1 ⟨0, Nat.zero_lt_succ n⟩ := by
      simpa [posC, h] using (e1.apply_symm_apply ⟨c, by omega⟩).symm
    have : c = a := by simpa [e1] using congrArg Fin.val hval
    exact hne this.symm
  let b : Equiv.Perm (Fin (n + 1)) := (Equiv.swap ⟨1, by omega⟩ posC).trans e1
  have hb0 : bVal n b 0 = a := by
    rw [bVal_of_le b (Nat.zero_le n)]
    have h01 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    simp only [b, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01 hposC_ne.symm]
    simp [e1]
  have hb1 : bVal n b 1 = c := by
    rw [bVal_of_le b h1le]
    simp [b, posC]
  let d0 : ResProof (clauseSetC n) (clauseCPrime n b 1 1) :=
    derivation_l13 n ⟨1, 1, le_refl 1, h1le⟩ b
  let σ : NiaVar → niaLang.Term NiaVar := fun v ↦
    match v with
    | .x 1 => t₁
    | .x 2 => t₂
    | _ => .var v
  refine ⟨(ResProof.subst σ d0).cast ?_⟩
  rw [clauseCPrime, Clause.subst_mk, sucRange_empty b _ (by omega), Multiset.map_zero,
    antCPrime_succ, antCPrime_zero, hb0, hb1]
  simp only [Multiset.map_cons, Multiset.map_singleton, eqAtom_subst, fnTerm_subst, numTerm_subst,
    xVar_subst, σ]
  congr 1
  change eqAtom (fnTerm t₂) (numTerm c) ::ₘ eqAtom (fnTerm t₁) (numTerm a) ::ₘ 0 =
    eqAtom (fnTerm t₁) (numTerm a) ::ₘ eqAtom (fnTerm t₂) (numTerm c) ::ₘ 0
  rw [Multiset.cons_swap]

private theorem derivation_single_imp {n a d : ℕ} (ha : a ≤ n) (hd : d ≤ n) (hne : a ≠ d)
    (t₁ : niaLang.Term NiaVar) (v : NiaVar) :
    Nonempty (ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm t₁) (numTerm a)}, {eqAtom (fnTerm (.var v)) (numTerm a)}⟩) := by
  obtain ⟨dpair⟩ := derivation_pair_neg_distinct ha hd hne t₁ (.var v)
  have h1le : 1 ≤ n := by omega
  let e1 : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨0, Nat.zero_lt_succ n⟩ ⟨a, by omega⟩
  let posD : Fin (n + 1) := e1.symm ⟨d, by omega⟩
  have hposD_ne : posD ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
    intro h
    have hval : (⟨d, by omega⟩ : Fin (n + 1)) = e1 ⟨0, Nat.zero_lt_succ n⟩ := by
      simpa [posD, h] using (e1.apply_symm_apply ⟨d, by omega⟩).symm
    have : d = a := by simpa [e1] using congrArg Fin.val hval
    exact hne this.symm
  let b : Equiv.Perm (Fin (n + 1)) := (Equiv.swap ⟨1, by omega⟩ posD).trans e1
  have hb0 : bVal n b 0 = a := by
    rw [bVal_of_le b (Nat.zero_le n)]
    have h01 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    simp only [b, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01 hposD_ne.symm]
    simp [e1]
  have hb1 : bVal n b 1 = d := by
    rw [bVal_of_le b h1le]
    simp [b, posD]
  let dC5 : ResProof (clauseSetC n) ⟨0, sucRange n b (.var v) 0 n⟩ :=
    (ResProof.subst (fun _ ↦ .var v)
      (ResProof.axiom_ (clauseC5 n) (clauseC5_mem_clauseSetC n))).cast
      (clauseC5_subst_eq_sucRange n b (.var v))
  let Pd := eqAtom (fnTerm (.var v)) (numTerm d)
  let Pa := eqAtom (fnTerm (.var v)) (numTerm a)
  let dC5' : ResProof (clauseSetC n) ⟨0, Pd ::ₘ Pa ::ₘ sucRange n b (.var v) 2 n⟩ :=
    dC5.cast (by
      congr 1
      rw [sucRange_cons_left b _ (Nat.zero_le n), sucRange_cons_left b _ h1le, hb0, hb1,
        Multiset.cons_swap])
  let dpair' : ResProof (clauseSetC n) ⟨Pd ::ₘ {eqAtom (fnTerm t₁) (numTerm a)}, 0⟩ :=
    dpair.cast (by
      congr 1
      change eqAtom (fnTerm t₁) (numTerm a) ::ₘ Pd ::ₘ 0 =
        Pd ::ₘ eqAtom (fnTerm t₁) (numTerm a) ::ₘ 0
      rw [Multiset.cons_swap])
  have hnot₁ : Pd ∉ (Pa ::ₘ sucRange n b (.var v) 2 n).map (·.subst Term.var) := by
    simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_cons, not_or]
    refine ⟨fun h ↦ hne (numTerm_inj (eqAtom_inj h).2).symm, ?_⟩
    have := not_mem_sucRange (i₀ := 1) (lo := 2) b (.var v) h1le (le_refl n) (Or.inl (by omega))
    rwa [hb1] at this
  have hnot₂ : Pd ∉
      (({eqAtom (fnTerm t₁) (numTerm a)} : Multiset (AtomicFormula NiaVar)).map
        (·.subst Term.var)) := by
    simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
    intro h
    exact hne (numTerm_inj (eqAtom_inj h).2).symm
  let dstep0 : ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm t₁) (numTerm a)}, Pa ::ₘ sucRange n b (.var v) 2 n⟩ :=
    (ResProof.res Term.var Pd Pd Pd (by simp) (by simp) hnot₁ hnot₂ dC5' dpair').cast (by simp)
  have hstrip : ∀ (m : ℕ), 2 ≤ m → m ≤ n + 1 →
      Nonempty (ResProof (clauseSetC n)
        ⟨{eqAtom (fnTerm t₁) (numTerm a)}, Pa ::ₘ sucRange n b (.var v) m n⟩) := by
    intro m hm2 hmn
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k < 2
      · have hk : k = 1 := by omega
        subst hk
        exact ⟨dstep0⟩
      · obtain ⟨dk⟩ := ih (by omega) (by omega)
        let Pk := eqAtom (fnTerm (.var v)) (numTerm (bVal n b k))
        let dk' : ResProof (clauseSetC n)
            ⟨{eqAtom (fnTerm t₁) (numTerm a)}, Pk ::ₘ Pa ::ₘ sucRange n b (.var v) (k + 1) n⟩ :=
          dk.cast (by
            congr 1
            rw [sucRange_cons_left b (.var v) (by omega), Multiset.cons_swap])
        let dneg : ResProof (clauseSetC n) ⟨Pk ::ₘ 0, 0⟩ :=
          (ResProof.subst (fun _ ↦ .var v)
            (derivation_unit_neg n (bVal n b k) (bVal_le n b k))).cast (by
              simp [Clause.subst_mk, Pk])
        have hnotk : Pk ∉ (Pa ::ₘ sucRange n b (.var v) (k + 1) n).map (·.subst Term.var) := by
          simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_cons, not_or]
          refine ⟨fun h ↦ ?_, not_mem_sucRange (i₀ := k) b (.var v) (by omega) (le_refl n)
            (Or.inl (by omega))⟩
          have hnum := numTerm_inj (eqAtom_inj h).2
          rw [← hb0] at hnum
          have := bVal_inj (by omega) (Nat.zero_le n) hnum
          omega
        exact ⟨(ResProof.res Term.var Pk Pk Pk (by simp) (by simp) hnotk (by simp) dk' dneg).cast
          (by simp)⟩
  obtain ⟨dfin⟩ := hstrip (n + 1) (by omega) (le_refl _)
  exact ⟨dfin.cast (by rw [sucRange_empty b _ (Nat.lt_succ_self n)]; rfl)⟩

private theorem derivation_pair_neg_same {n a : ℕ} (ha : a ≤ n) (hn : 1 ≤ n)
    (t₁ t₂ : niaLang.Term NiaVar) :
    Nonempty (ResProof (clauseSetC n)
      ⟨{eqAtom (fnTerm t₁) (numTerm a), eqAtom (fnTerm t₂) (numTerm a)}, 0⟩) := by
  have hd : ∃ d ≤ n, a ≠ d := by
    by_cases ha0 : a = 0
    · exact ⟨1, hn, by omega⟩
    · exact ⟨0, Nat.zero_le n, ha0⟩
  obtain ⟨d, hdn, hne⟩ := hd
  obtain ⟨dimp0⟩ := derivation_single_imp ha hdn hne (.var .alpha) .beta
  let M := iterMaxTerm 0 xVar (succTerm t₂)
  let σ : NiaVar → niaLang.Term NiaVar := fun u ↦
    match u with
    | .alpha => t₁
    | .beta => M
    | _ => .var u
  let P := eqAtom (fnTerm M) (numTerm a)
  let d1 : ResProof (clauseSetC n) ⟨{eqAtom (fnTerm t₁) (numTerm a)}, P ::ₘ 0⟩ :=
    (ResProof.subst σ dimp0).cast (by simp [σ, P, M])
  let d2_raw := derivation_cor_third n 0 a ha
  let d2 : ResProof (clauseSetC n) ⟨P ::ₘ {eqAtom (fnTerm t₂) (numTerm a)}, 0⟩ :=
    (ResProof.subst (fun _ ↦ t₂) d2_raw).cast (by
      rw [Clause.subst_mk]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.map_zero, eqAtom_subst, fnTerm_subst, numTerm_subst, xVar_subst,
        iterMaxTerm_subst, succTerm_subst]
      rw [iterMaxTerm_zero_congr (fun _ ↦ t₂) xVar (succTerm t₂)]
      congr 1
      change eqAtom (fnTerm t₂) (numTerm a) ::ₘ P ::ₘ 0 =
        P ::ₘ eqAtom (fnTerm t₂) (numTerm a) ::ₘ 0
      rw [Multiset.cons_swap])
  have hnot₂ : P ∉
      (({eqAtom (fnTerm t₂) (numTerm a)} : Multiset (AtomicFormula NiaVar)).map
        (·.subst Term.var)) := by
    simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
    intro h
    exact iterMaxTerm_zero_succ_ne xVar t₂ (fnTerm_inj (eqAtom_inj h).1)
  exact ⟨(ResProof.res Term.var P P P (by simp) (by simp) (by simp) hnot₂ d1 d2).cast (by simp)⟩

/-- Lemma `lem:lbase` (`main.tex:572-575`): for all `0 ≤ n`, `-1 ≤ k ≤ n`, variable `zv`, and
bijection `b : Equiv.Perm (Fin (n + 1))`, the literal clause `c_b(k, n, zv)` (`main.tex:564-570`)
is derivable by resolution from `C(n)`. -/
theorem lem_lbase (n : ℕ) (k : ℤ) (hk1 : -1 ≤ k) (hk2 : k ≤ n)
    (zv : NiaVar) (b : Equiv.Perm (Fin (n + 1))) :
    Nonempty (ResProof (clauseSetC n) (clauseC n b k n zv)) := by
  by_cases hkm1 : k = -1
  · subst hkm1
    have hclause : clauseC n b (-1) n zv = ⟨0, sucRange n 1 (.var zv) 0 n⟩ := by
      simp [clauseC]
    rw [hclause]
    exact ⟨(ResProof.subst (fun _ ↦ .var zv)
      (ResProof.axiom_ (clauseC5 n) (clauseC5_mem_clauseSetC n))).cast
      (clauseC5_subst_eq_sucRange n 1 (.var zv))⟩
  · have hk0 : 0 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
    have hmn : m ≤ n := by omega
    have hclause : clauseC n b m n zv =
        ⟨(Finset.Icc 0 m).val.map fun i ↦
            eqAtom (fnTerm (xVar (bVal n b i))) (numTerm (bVal n b i)),
          sucRange n b (iterMaxTerm n xVar (.var zv)) (m + 1) n⟩ := by
      have hm_ne : (m : ℤ) ≠ -1 := by omega
      have hnotlt : ¬ (m : ℤ) < 0 := by omega
      have hto : ((m : ℤ) + 1).toNat = m + 1 := by omega
      simp only [clauseC, hm_ne, false_and, ↓reduceIte, hnotlt, Int.toNat_natCast, hto]
      split_ifs with hlt
      · have hgt : n < m + 1 := by omega
        rw [sucRange_empty b _ hgt]
      · rfl
    rw [hclause]
    by_cases hn0 : n = 0
    · subst hn0
      have hm0 : m = 0 := by omega
      subst hm0
      rw [sucRange_empty b _ (by omega)]
      have hIcc : Finset.Icc 0 0 = {0} := by decide
      have hb0 : bVal 0 b 0 = 0 := Nat.le_zero.mp (bVal_le 0 b 0)
      rw [hIcc, Finset.singleton_val, Multiset.map_singleton, hb0]
      exact ⟨(ResProof.subst (fun _ ↦ xVar 0) (derivation_unit_neg 0 0 (le_refl 0))).cast (by
        simp [Clause.subst_mk])⟩
    · have hn1 : 1 ≤ n := by omega
      let M := iterMaxTerm n xVar (.var zv)
      have hrec : ∀ (r : ℕ), r ≤ n →
          Nonempty (ResProof (clauseSetC n)
            ⟨(Finset.Icc 0 r).val.map fun i ↦
                eqAtom (fnTerm (xVar (bVal n b i))) (numTerm (bVal n b i)),
              sucRange n b M (r + 1) n⟩) := by
        intro r hr
        induction r with
        | zero =>
          let P := eqAtom (fnTerm M) (numTerm (bVal n b 0))
          let d1_raw : ResProof (clauseSetC n) ⟨0, sucRange n b M 0 n⟩ :=
            (ResProof.subst (fun _ ↦ M)
              (ResProof.axiom_ (clauseC5 n) (clauseC5_mem_clauseSetC n))).cast
              (clauseC5_subst_eq_sucRange n b M)
          let d1 : ResProof (clauseSetC n) ⟨0, P ::ₘ sucRange n b M 1 n⟩ :=
            d1_raw.cast (by rw [sucRange_cons_left b M (Nat.zero_le n)])
          obtain ⟨d2_raw⟩ :=
            derivation_pair_neg_same (bVal_le n b 0) hn1 (xVar (bVal n b 0)) M
          let d2 : ResProof (clauseSetC n)
              ⟨P ::ₘ {eqAtom (fnTerm (xVar (bVal n b 0))) (numTerm (bVal n b 0))}, 0⟩ :=
            d2_raw.cast (by
              congr 1
              change eqAtom (fnTerm (xVar (bVal n b 0))) (numTerm (bVal n b 0)) ::ₘ P ::ₘ 0 =
                P ::ₘ eqAtom (fnTerm (xVar (bVal n b 0))) (numTerm (bVal n b 0)) ::ₘ 0
              rw [Multiset.cons_swap])
          have hnot₁ : P ∉ (sucRange n b M 1 n).map (·.subst Term.var) := by
            simpa [Multiset.map_id', AtomicFormula.subst_var] using
              not_mem_sucRange (i₀ := 0) b M (Nat.zero_le n) (le_refl n) (Or.inl (by omega))
          have hnot₂ : P ∉
              (({eqAtom (fnTerm (xVar (bVal n b 0))) (numTerm (bVal n b 0))} :
                Multiset (AtomicFormula NiaVar)).map (·.subst Term.var)) := by
            simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
            intro h
            exact iterMaxTerm_ne_xVar n xVar (.var zv) (bVal n b 0) (fnTerm_inj (eqAtom_inj h).1)
          refine ⟨(ResProof.res Term.var P P P (by simp) (by simp) hnot₁ hnot₂ d1 d2).cast ?_⟩
          simp
        | succ r ih =>
          obtain ⟨d1_raw⟩ := ih (by omega)
          let P := eqAtom (fnTerm M) (numTerm (bVal n b (r + 1)))
          let d1 : ResProof (clauseSetC n)
              ⟨(Finset.Icc 0 r).val.map fun i ↦
                  eqAtom (fnTerm (xVar (bVal n b i))) (numTerm (bVal n b i)),
                P ::ₘ sucRange n b M (r + 2) n⟩ :=
            d1_raw.cast (by rw [sucRange_cons_left b M hr])
          obtain ⟨d2_raw⟩ :=
            derivation_pair_neg_same (bVal_le n b (r + 1)) hn1 (xVar (bVal n b (r + 1))) M
          let d2 : ResProof (clauseSetC n)
              ⟨P ::ₘ {eqAtom (fnTerm (xVar (bVal n b (r + 1)))) (numTerm (bVal n b (r + 1)))},
                0⟩ :=
            d2_raw.cast (by
              congr 1
              change eqAtom (fnTerm (xVar (bVal n b (r + 1)))) (numTerm (bVal n b (r + 1))) ::ₘ
                  P ::ₘ 0 =
                P ::ₘ eqAtom (fnTerm (xVar (bVal n b (r + 1)))) (numTerm (bVal n b (r + 1))) ::ₘ 0
              rw [Multiset.cons_swap])
          have hnot₁ : P ∉ (sucRange n b M (r + 2) n).map (·.subst Term.var) := by
            simpa [Multiset.map_id', AtomicFormula.subst_var] using
              not_mem_sucRange (i₀ := r + 1) b M hr (le_refl n) (Or.inl (by omega))
          have hnot₂ : P ∉
              (({eqAtom (fnTerm (xVar (bVal n b (r + 1)))) (numTerm (bVal n b (r + 1)))} :
                Multiset (AtomicFormula NiaVar)).map (·.subst Term.var)) := by
            simp only [Multiset.map_id', AtomicFormula.subst_var, Multiset.mem_singleton]
            intro h
            exact iterMaxTerm_ne_xVar n xVar (.var zv) (bVal n b (r + 1))
              (fnTerm_inj (eqAtom_inj h).1)
          refine ⟨(ResProof.res Term.var P P P (by simp) (by simp) hnot₁ hnot₂ d1 d2).cast ?_⟩
          have hins : Finset.Icc 0 (r + 1) = insert (r + 1) (Finset.Icc 0 r) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnotmem : r + 1 ∉ Finset.Icc 0 r := by simp
          simp only [Multiset.map_id', AtomicFormula.subst_var, add_zero, hins,
            Finset.insert_val_of_notMem hnotmem, Multiset.map_cons]
          congr 1
          rw [add_comm, Multiset.singleton_add]
      exact hrec m hmn

end Papers.arxiv_1503_08551
