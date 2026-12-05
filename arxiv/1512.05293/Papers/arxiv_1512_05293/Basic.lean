module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Hassan Jolany, Cristina
   B. Corcino, Takao Komatsu, "On Generalized Multi Poly-Euler and Multi Poly-Bernoulli
   Polynomials", arXiv:1512.05293v1, https://arxiv.org/abs/1512.05293v1. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Multiple Polylogarithms, Generalized Multi Poly-Euler Polynomials, and Frobenius–Euler Series

This module establishes the foundational power-series and polynomial definitions for
`arXiv:1512.05293`:
* the formal multiple polylogarithm series `multiPolylogSeries` (`\eqref{multipolylog}`), its
  bridges to `PowerSeries.polylogSeries` and `MultipleZeta.multiplePolylog`, and the differential
  recurrences of `\eqref{df}`;
* the generalized multi poly-Euler exponential generating series `multiPolyEulerSeries` and
  polynomials `multiPolyEulerPoly` (`\eqref{multipolyeuler}`), together with real specializations
  `multiPolyEulerReal` ($E_n^{(k_1,\dots,k_r)}(x; a, b, c)$) and `multiPolyEulerTwoParamReal`
  ($E_n^{(k_1,\dots,k_r)}(x; a, b)$), Section 1 expansion/translation/derivative/addition
  identities (`\eqref{prop1}`, `\eqref{prop2}`, `\eqref{prop4}`), and convergent analytic series;
* the higher-order Frobenius–Euler generating series `frobeniusEulerSeries` and polynomials
  `frobeniusEulerPoly` ($H_n^{(s)}(x; \lambda)$).

## Main declarations

- `multiPolylogCoeff`, `multiPolylogSeries`, `multiPolylogSeries_nil`,
  `multiPolylogSeries_singleton`, `X_mul_derivative_multiPolylogSeries_concat`,
  `one_sub_X_mul_derivative_multiPolylogSeries_concat_one`: formal multiple polylogarithm series
  and differential recurrences (`\eqref{multipolylog}`, `\eqref{df}`).
- `multiPolyEulerSeries`, `multiPolyEulerCoeff`, `multiPolyEulerPoly`, `multiPolyEulerReal`,
  `multiPolyEulerTwoParamReal`, `multiPolyEuler_eq_sum_binomial`,
  `multiPolyEuler_eq_rescale_shift`, `derivative_multiPolyEulerPoly_succ`,
  `multiPolyEuler_add`: generalized multi poly-Euler series, polynomials, and Section 1 identities.
- `frobeniusEulerSeries`, `frobeniusEulerCoeff`, `frobeniusEulerPoly`,
  `frobeniusEulerSeries_one`: higher-order Frobenius–Euler series and polynomials.

## Source correspondence

- `main.tex` (`arXiv:1512.05293`):
  - `\eqref{multipolylog}`: `multiPolylogCoeff`, `multiPolylogSeries`
  - `\eqref{multipolyeuler}`, `\eqref{prop1}`, `\eqref{prop2}`, `\eqref{prop4}`:
    `multiPolyEulerSeries`, `multiPolyEulerCoeff`, `multiPolyEulerPoly`, `multiPolyEulerReal`,
    `multiPolyEulerTwoParamReal`, `multiPolyEuler_eq_sum_binomial`,
    `multiPolyEuler_eq_rescale_shift`, `derivative_multiPolyEulerPoly_succ`,
    `multiPolyEuler_add`
  - `\eqref{df}`: `X_mul_derivative_multiPolylogSeries_concat`,
    `one_sub_X_mul_derivative_multiPolylogSeries_concat_one`
-/

@[expose] public section

namespace Papers.arxiv_1512_05293

open Finset PowerSeries
open scoped Polynomial

/-! ### 1. Formal Multiple Polylogarithm Power Series -/

section MultiplePolylogSeries

/-- Coefficient $[X^m]\,\mathrm{Li}_{(k_1,\dots,k_r)}(X) \in \mathbb{Q}$ in natural tuple order
$k = [k_1,\dots,k_r] \in \mathbb{Z}^r$, with $[X^m]\,\mathrm{Li}_{[]}(X) = \delta_{m,0}$.
For $k \ne []$, writing $k' = k.\mathrm{dropLast}$ and $k_r = k.\mathrm{getLast}$,
$[X^m]\,\mathrm{Li}_k(X) = \sum_{0 < m_1 < \dots < m_{r-1} < m}
\bigl(\prod_{j=1}^{r-1} m_j^{-k_j}\bigr) m^{-k_r}$. -/
def multiPolylogTupleCoeff (k : List ℤ) (m : ℕ) : ℚ :=
  if hk : k = [] then
    if m = 0 then 1 else 0
  else if m = 0 then
    0
  else
    ∑ s ∈ ((Finset.Ico 1 m).powersetCard k.dropLast.length).attach,
      (∏ j : Fin k.dropLast.length,
        (((s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2).1 j : ℚ) ^
          (k.dropLast[j]))⁻¹) *
        ((m : ℚ) ^ (k.getLast hk))⁻¹

/-- Coefficient of $\mathrm{Li}_{[]}(X)$ is $\delta_{m,0}$. -/
@[simp]
theorem multiPolylogTupleCoeff_nil (m : ℕ) :
    multiPolylogTupleCoeff [] m = if m = 0 then 1 else 0 := rfl

/-- Constant coefficient of $\mathrm{Li}_k(X)$ for any nonempty index tuple $k$ is $0$. -/
@[simp]
theorem multiPolylogTupleCoeff_zero_of_ne_nil {k : List ℤ} (hk : k ≠ []) :
    multiPolylogTupleCoeff k 0 = 0 := by
  simp [multiPolylogTupleCoeff, hk]

/-- Non-attach coefficient formula for nonempty index tuple $k$ at $m + 1$ with explicit
prefix length $r = k.\mathrm{dropLast}.\mathrm{length}$. -/
theorem multiPolylogTupleCoeff_of_ne_nil {k : List ℤ} (hk : k ≠ []) (r : ℕ)
    (hr : k.dropLast.length = r) (m : ℕ) :
    multiPolylogTupleCoeff k (m + 1) =
      ∑ s ∈ (Finset.Ico 1 (m + 1)).powersetCard r,
        if h : s.card = r then
          (∏ j : Fin r,
            (((s.orderIsoOfFin h).1 j : ℚ) ^ (k.dropLast[(j : ℕ)]'(hr ▸ j.2)))⁻¹) *
            (((m + 1 : ℕ) : ℚ) ^ (k.getLast hk))⁻¹
        else 0 := by
  subst hr
  rw [multiPolylogTupleCoeff, dite_eq_right (fun h ↦ hk h), ite_eq_right (Nat.succ_ne_zero m)]
  refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ s.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    (fun s _ ↦ ?_)
  simp only [(Finset.mem_powersetCard.mp s.2).2, Fin.getElem_fin, ↓reduceDIte]

/-- Coefficient formula at `k' ++ [k_r]` for $m \ge 1$. -/
theorem multiPolylogTupleCoeff_concat_succ (k' : List ℤ) (k_r : ℤ) (m : ℕ) :
    multiPolylogTupleCoeff (k' ++ [k_r]) (m + 1) =
      ∑ s ∈ ((Finset.Ico 1 (m + 1)).powersetCard k'.length).attach,
        (∏ j : Fin k'.length,
          (((s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2).1 j : ℚ) ^ (k'[j]))⁻¹) *
          (((m + 1 : ℕ) : ℚ) ^ k_r)⁻¹ := by
  have hne : k' ++ [k_r] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  rw [multiPolylogTupleCoeff_of_ne_nil hne k'.length (by simp), List.getLast_append_singleton k']
  have hdrop : (k' ++ [k_r]).dropLast = k' := by simp
  simp only [hdrop]
  symm
  refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ s.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    (fun s _ ↦ ?_)
  simp only [(Finset.mem_powersetCard.mp s.2).2, Fin.getElem_fin, ↓reduceDIte]

/-- For any $k \in \mathbb{Z}^r$ and $m < r$, `multiPolylogTupleCoeff k m = 0`. -/
theorem multiPolylogTupleCoeff_eq_zero_of_lt {k : List ℤ} {m : ℕ} (hm : m < k.length) :
    multiPolylogTupleCoeff k m = 0 := by
  have hk : k ≠ [] := by
    rintro rfl
    exact Nat.not_lt_zero m hm
  cases m with
  | zero => exact multiPolylogTupleCoeff_zero_of_ne_nil hk
  | succ m =>
    rw [multiPolylogTupleCoeff, dite_eq_right (fun h ↦ hk h), ite_eq_right (Nat.succ_ne_zero m)]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hcard_eq := (Finset.mem_powersetCard.mp s.2).2
    have hcard_le := Finset.card_le_card (Finset.mem_powersetCard.mp s.2).1
    have hdrop : k.dropLast.length + 1 = k.length := by
      rw [List.length_dropLast]
      have : 0 < k.length := List.length_pos_of_ne_nil hk
      omega
    simp only [Nat.card_Ico, Nat.add_sub_cancel] at hm hcard_le ⊢
    omega

/-- Singleton coefficient: `multiPolylogTupleCoeff [k₁] m` is `0` at `0` and
`(m ^ k₁)⁻¹` for $m \ge 1$. -/
@[simp]
theorem multiPolylogTupleCoeff_singleton (k₁ : ℤ) (m : ℕ) :
    multiPolylogTupleCoeff [k₁] m = if m = 0 then 0 else ((m : ℚ) ^ k₁)⁻¹ := by
  cases m with
  | zero => rfl
  | succ m =>
    have h1 : ([k₁] : List ℤ) = [] ++ [k₁] := rfl
    rw [h1, multiPolylogTupleCoeff_concat_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.length_nil,
      Finset.powersetCard_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Finset.sum_const, Finset.card_attach, Finset.card_singleton, one_smul]

/-- Formal multiple polylogarithm power series
$\mathrm{Li}_{(k_1,\dots,k_r)}(X) = \sum_{0 < m_1 < \dots < m_r}
\frac{X^{m_r}}{m_1^{k_1}\cdots m_r^{k_r}} \in R\llbracket X \rrbracket$
over any commutative $\mathbb{Q}$-algebra $R$. -/
def multiPolylogTupleSeries (R : Type*) [CommRing R] [Algebra ℚ R] (k : List ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ algebraMap ℚ R (multiPolylogTupleCoeff k m)

/-- Definitional formula for `multiPolylogTupleSeries`. -/
theorem multiPolylogTupleSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (k : List ℤ) :
    multiPolylogTupleSeries R k =
      PowerSeries.mk fun m ↦ algebraMap ℚ R (multiPolylogTupleCoeff k m) := rfl

/-- Coefficient of $X^m$ in `multiPolylogTupleSeries R k`. -/
@[simp]
theorem coeff_multiPolylogTupleSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : List ℤ) (m : ℕ) :
    coeff m (multiPolylogTupleSeries R k) = algebraMap ℚ R (multiPolylogTupleCoeff k m) :=
  coeff_mk _ _

/-- Empty-index multiple polylogarithm series: $\mathrm{Li}_{[]}(X) = 1$. -/
@[simp]
theorem multiPolylogTupleSeries_nil (R : Type*) [CommRing R] [Algebra ℚ R] :
    multiPolylogTupleSeries R [] = 1 := by
  ext m
  cases m with
  | zero => simp
  | succ m => simp

/-- Singleton multiple polylogarithm series over `ℚ` agrees with `PowerSeries.polylogSeries`. -/
@[simp]
theorem multiPolylogTupleSeries_singleton_rat (k₁ : ℤ) :
    multiPolylogTupleSeries ℚ [k₁] = PowerSeries.polylogSeries k₁ := by
  ext m
  cases m <;> simp [PowerSeries.polylogSeries_def]

/-- Constant coefficient of `multiPolylogTupleSeries` for nonempty index list is `0`. -/
@[simp]
theorem constantCoeff_multiPolylogTupleSeries_of_ne_nil (R : Type*) [CommRing R] [Algebra ℚ R]
    {k : List ℤ} (hk : k ≠ []) :
    constantCoeff (multiPolylogTupleSeries R k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_multiPolylogTupleSeries,
    multiPolylogTupleCoeff_zero_of_ne_nil hk, map_zero]

/-- Ring homomorphisms between commutative `ℚ`-algebras preserve `multiPolylogTupleSeries`. -/
@[simp]
theorem map_multiPolylogTupleSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : List ℤ) :
    map f (multiPolylogTupleSeries R k) = multiPolylogTupleSeries S k := by
  ext m
  simp [RingHom.map_rat_algebraMap]

/-- First branch of Eq. `\eqref{df}`: for any index tuple $k' ++ [k_r]$,
$X \cdot \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_{k' ++ [k_r]}(X) =
\mathrm{Li}_{k' ++ [k_r - 1]}(X)$. -/
theorem X_mul_derivative_multiPolylogTupleSeries_concat
    (R : Type*) [CommRing R] [Algebra ℚ R] (k' : List ℤ) (k_r : ℤ) :
    X * d⁄dX (multiPolylogTupleSeries R (k' ++ [k_r])) =
      multiPolylogTupleSeries R (k' ++ [k_r - 1]) := by
  have hne : k' ++ [k_r - 1] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  ext m
  cases m with
  | zero =>
    rw [coeff_zero_X_mul, coeff_multiPolylogTupleSeries,
      multiPolylogTupleCoeff_zero_of_ne_nil hne, map_zero]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_multiPolylogTupleSeries,
      coeff_multiPolylogTupleSeries, multiPolylogTupleCoeff_concat_succ,
      multiPolylogTupleCoeff_concat_succ]
    simp only [← map_natCast (algebraMap ℚ R), ← map_one (algebraMap ℚ R), ← map_add]
    rw [← map_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [zpow_sub₀ hm_ne, zpow_one, div_eq_mul_inv, mul_inv, inv_inv, Nat.cast_add_one]
    ring

private lemma coeff_multiPolylogTupleCoeff_concat_zero_succ
    (k'' : List ℤ) (a : ℤ) (m : ℕ) :
    multiPolylogTupleCoeff ((k'' ++ [a]) ++ [0]) (m + 1) =
      ∑ j ∈ Finset.Ico 1 (m + 1), multiPolylogTupleCoeff (k'' ++ [a]) j := by
  have hne : (k'' ++ [a]) ++ [0] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  rw [multiPolylogTupleCoeff_of_ne_nil hne (k''.length + 1) (by simp),
    List.getLast_append_singleton (k'' ++ [a])]
  have hdrop : ((k'' ++ [a]) ++ [0]).dropLast = k'' ++ [a] := by simp
  simp only [hdrop, zpow_zero, inv_one, mul_one]
  have hsigma_eq :
      (∑ p ∈ (Finset.Ico 1 (m + 1)).sigma (fun j ↦ (Finset.Ico 1 j).powersetCard k''.length),
        if h : p.2.card = k''.length then
          (∏ idx : Fin k''.length,
            (((p.2.orderIsoOfFin h).1 idx : ℚ) ^ (k''[idx]))⁻¹) *
              ((p.1 : ℚ) ^ a)⁻¹
        else 0) =
      ∑ s ∈ (Finset.Ico 1 (m + 1)).powersetCard (k''.length + 1),
        if h : s.card = k''.length + 1 then
          ∏ idx : Fin (k''.length + 1),
            (((s.orderIsoOfFin h).1 idx : ℚ) ^ ((k'' ++ [a])[(idx : ℕ)]'(by
              rw [List.length_append, List.length_singleton]; exact idx.2)))⁻¹
        else 0 := by
    refine Finset.sum_bij (fun p _ ↦ insert p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨j, t⟩ hp
      rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_powersetCard] at hp
      have hj_not_mem : j ∉ t := fun hjt ↦ (Finset.mem_Ico.mp (hp.2.1 hjt)).2.false
      rw [Finset.mem_powersetCard, Finset.card_insert_of_notMem hj_not_mem, hp.2.2]
      refine ⟨fun x hx ↦ ?_, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact Finset.mem_Ico.mpr hp.1
      · have hxt' := Finset.mem_Ico.mp (hp.2.1 hxt)
        exact Finset.mem_Ico.mpr ⟨hxt'.1, lt_trans hxt'.2 hp.1.2⟩
    · rintro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_powersetCard] at hp₁ hp₂
      have hj₁_max : ∀ x ∈ insert j₁ t₁, x ≤ j₁ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_rfl
        · exact le_of_lt (Finset.mem_Ico.mp (hp₁.2.1 hxt)).2
      have hj₂_max : ∀ x ∈ insert j₂ t₂, x ≤ j₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_rfl
        · exact le_of_lt (Finset.mem_Ico.mp (hp₂.2.1 hxt)).2
      have hj_eq : j₁ = j₂ := le_antisymm
        (hj₂_max j₁ (heq ▸ Finset.mem_insert_self j₁ t₁))
        (hj₁_max j₂ (heq.symm ▸ Finset.mem_insert_self j₂ t₂))
      subst hj_eq
      have hj₁_not_mem : j₁ ∉ t₁ := fun h ↦ (Finset.mem_Ico.mp (hp₁.2.1 h)).2.false
      have hj₂_not_mem : j₁ ∉ t₂ := fun h ↦ (Finset.mem_Ico.mp (hp₂.2.1 h)).2.false
      have ht_eq : t₁ = t₂ := by
        ext x
        constructor
        · intro hx
          have hx' : x ∈ insert j₁ t₂ := heq ▸ Finset.mem_insert_of_mem hx
          rcases Finset.mem_insert.mp hx' with rfl | hx2
          · exact absurd hx hj₁_not_mem
          · exact hx2
        · intro hx
          have hx' : x ∈ insert j₁ t₁ := heq.symm ▸ Finset.mem_insert_of_mem hx
          rcases Finset.mem_insert.mp hx' with rfl | hx1
          · exact absurd hx hj₂_not_mem
          · exact hx1
      subst ht_eq
      rfl
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let j := s.max' hs_ne
      let t := s.erase j
      have hj_mem : j ∈ s := Finset.max'_mem s hs_ne
      refine ⟨⟨j, t⟩, ?_, Finset.insert_erase hj_mem⟩
      rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_powersetCard]
      refine ⟨Finset.mem_Ico.mp (hs.1 hj_mem), ⟨fun x hx ↦ ?_, ?_⟩⟩
      · obtain ⟨hx_ne, hx_s⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hs.1 hx_s)).1,
          lt_of_le_of_ne (Finset.le_max' s x hx_s) hx_ne⟩
      · rw [Finset.card_erase_of_mem hj_mem, hs.2, Nat.add_sub_cancel]
    · rintro ⟨j, t⟩ hp
      rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_powersetCard] at hp
      have hj_not_mem : j ∉ t := fun h ↦ (Finset.mem_Ico.mp (hp.2.1 h)).2.false
      have hcard_ins : (insert j t).card = k''.length + 1 := by
        rw [Finset.card_insert_of_notMem hj_not_mem, hp.2.2]
      simp only [hp.2.2, hcard_ins, ↓reduceDIte]
      have h_last : ((insert j t).orderIsoOfFin hcard_ins).1 (Fin.last k''.length) = j := by
        have hmem_last : (((insert j t).orderIsoOfFin hcard_ins).1 (Fin.last k''.length) : ℕ) ∈
            insert j t := ((insert j t).orderIsoOfFin hcard_ins).1 (Fin.last k''.length) |>.2
        rcases Finset.mem_insert.mp hmem_last with h | h
        · exact h
        · exfalso
          have hlt_j : (((insert j t).orderIsoOfFin hcard_ins).1 (Fin.last k''.length) : ℕ) < j :=
            (Finset.mem_Ico.mp (hp.2.1 h)).2
          have hj_in : j ∈ insert j t := Finset.mem_insert_self j t
          let idx := ((insert j t).orderIsoOfFin hcard_ins).symm ⟨j, hj_in⟩
          have hle : idx ≤ Fin.last k''.length := Fin.le_last idx
          have hmono := ((insert j t).orderIsoOfFin hcard_ins).strictMono.monotone hle
          change (((insert j t).orderIsoOfFin hcard_ins).1 idx : ℕ) ≤
            (((insert j t).orderIsoOfFin hcard_ins).1 (Fin.last k''.length) : ℕ) at hmono
          have hval : ((((insert j t).orderIsoOfFin hcard_ins).1 idx) : ℕ) = j :=
            congrArg Subtype.val
              (((insert j t).orderIsoOfFin hcard_ins).apply_symm_apply ⟨j, hj_in⟩)
          rw [hval] at hmono
          exact not_le_of_gt hlt_j hmono
      have h_castSucc : ∀ idx : Fin k''.length,
          (((insert j t).orderIsoOfFin hcard_ins).1 idx.castSucc : ℕ) =
            ((t.orderIsoOfFin hp.2.2).1 idx : ℕ) := by
        have hinj : ∀ i₁ i₂ : Fin k''.length,
            (((insert j t).orderIsoOfFin hcard_ins).1 i₁.castSucc : ℕ) =
              (((insert j t).orderIsoOfFin hcard_ins).1 i₂.castSucc : ℕ) → i₁ = i₂ :=
          fun i₁ i₂ h ↦ Fin.castSucc_inj.mp
            (((insert j t).orderIsoOfFin hcard_ins).injective (Subtype.ext h))
        have hrange : ∀ idx : Fin k''.length,
            (((insert j t).orderIsoOfFin hcard_ins).1 idx.castSucc : ℕ) ∈ t := by
          intro idx
          have hm : (((insert j t).orderIsoOfFin hcard_ins).1 idx.castSucc : ℕ) ∈ insert j t :=
            ((insert j t).orderIsoOfFin hcard_ins).1 idx.castSucc |>.2
          rcases Finset.mem_insert.mp hm with h | h
          · exfalso
            have hlt := ((insert j t).orderIsoOfFin hcard_ins).strictMono
              (Fin.castSucc_lt_last idx)
            change (((insert j t).orderIsoOfFin hcard_ins).1 idx.castSucc : ℕ) <
              (((insert j t).orderIsoOfFin hcard_ins).1 (Fin.last k''.length) : ℕ) at hlt
            rw [h, h_last] at hlt
            exact lt_irrefl j hlt
          · exact h
        let f : Fin k''.length ↪o t :=
          { toFun := fun idx ↦ ⟨_, hrange idx⟩
            inj' := fun i₁ i₂ h ↦ hinj i₁ i₂ (congrArg (Subtype.val : t → ℕ) h)
            map_rel_iff' := by
              intro i₁ i₂
              exact ((insert j t).orderIsoOfFin hcard_ins).le_iff_le }
        let fIso : Fin k''.length ≃o t :=
          { toEquiv := Equiv.ofBijective f
              ((Fintype.bijective_iff_injective_and_card f).mpr
                ⟨f.injective, by simp [hp.2.2]⟩)
            map_rel_iff' := f.map_rel_iff' }
        have hf_eq : fIso = t.orderIsoOfFin hp.2.2 := Subsingleton.elim _ _
        intro idx
        exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe hf_eq) idx)
      rw [Fin.prod_univ_castSucc, h_last]
      simp only [Fin.getElem_fin, Fin.val_last, Fin.val_castSucc, List.getElem_append,
        Fin.is_lt, lt_irrefl, Nat.sub_self, List.getElem_singleton, ↓reduceDIte]
      congr 1
      refine Finset.prod_congr rfl fun idx _ ↦ ?_
      rw [h_castSucc idx]
  rw [← hsigma_eq, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_pos : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [multiPolylogTupleCoeff_concat_succ]
  symm
  refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ s.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)
    (fun s _ ↦ ?_)
  simp only [(Finset.mem_powersetCard.mp s.2).2, ↓reduceDIte]

/-- Second branch of Eq. `\eqref{df}`: when $k_r = 1$,
$(1 - X) \cdot \frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_{k' ++ [1]}(X) = \mathrm{Li}_{k'}(X)$. -/
theorem one_sub_X_mul_derivative_multiPolylogTupleSeries_concat_one
    (R : Type*) [CommRing R] [Algebra ℚ R] (k' : List ℤ) :
    (1 - X) * d⁄dX (multiPolylogTupleSeries R (k' ++ [1])) =
      multiPolylogTupleSeries R k' := by
  have hmulX : X * ((1 - X) * d⁄dX (multiPolylogTupleSeries R (k' ++ [1]))) =
      X * multiPolylogTupleSeries R k' := by
    calc
      X * ((1 - X) * d⁄dX (multiPolylogTupleSeries R (k' ++ [1])))
          = (1 - X) * (X * d⁄dX (multiPolylogTupleSeries R (k' ++ [1]))) := by ring
      _ = (1 - X) * multiPolylogTupleSeries R (k' ++ [0]) := by
          rw [X_mul_derivative_multiPolylogTupleSeries_concat]
          norm_num
      _ = X * multiPolylogTupleSeries R k' := by
          ext m
          cases m with
          | zero =>
            have hne0 : k' ++ [0] ≠ [] :=
              List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, coeff_zero_X_mul,
              coeff_multiPolylogTupleSeries, multiPolylogTupleCoeff_zero_of_ne_nil hne0, map_zero]
          | succ m =>
            rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_succ_X_mul,
              coeff_multiPolylogTupleSeries, coeff_multiPolylogTupleSeries,
              coeff_multiPolylogTupleSeries]
            cases hrev : k'.reverse with
            | nil =>
              have hk' : k' = [] := List.reverse_eq_nil_iff.mp hrev
              subst hk'
              simp only [List.nil_append, multiPolylogTupleCoeff_singleton,
                Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zpow_zero, inv_one]
              cases m with
              | zero => simp
              | succ m => simp
            | cons a revRest =>
              have hk' : k' = revRest.reverse ++ [a] := by
                have := congrArg List.reverse hrev
                simpa using this
              rw [hk', coeff_multiPolylogTupleCoeff_concat_zero_succ]
              cases m with
              | zero =>
                simp only [Finset.Ico_self, Finset.sum_empty,
                  multiPolylogTupleCoeff_zero_of_ne_nil
                    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
                  map_zero, sub_self]
              | succ m =>
                rw [coeff_multiPolylogTupleCoeff_concat_zero_succ, ← map_sub]
                congr 1
                rw [Finset.sum_Ico_succ_top (by omega)]
                ring
  ext m
  have hm := congrArg (coeff (m + 1)) hmulX
  rwa [coeff_succ_X_mul, coeff_succ_X_mul] at hm

end MultiplePolylogSeries

/-! ### 2. Generalized Multi Poly-Euler Series and Polynomials -/

section RescaleSubst

variable {R : Type*} [CommRing R]

/-- Rescaling distributes over `PowerSeries.subst` when the inner series has zero constant term. -/
theorem rescale_subst_of_constantCoeff_zero {F G : R⟦X⟧} (hG : constantCoeff G = 0) (a : R) :
    rescale a (F.subst G) = F.subst (rescale a G) := by
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by rwa [← constantCoeff_eq]
  have hsubG : HasSubst G := HasSubst.of_constantCoeff_zero hG0
  have hsubA : HasSubst (a • (X : R⟦X⟧)) := HasSubst.smul_X' a
  rw [rescale_eq_subst, subst_comp_subst_apply hsubG hsubA, ← rescale_eq_subst]

end RescaleSubst

section MultiPolyEuler

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Divided exponential series $\mathrm{divExp}(c) = \sum_{n=0}^\infty \frac{c^{n+1}}{(n+1)!} X^n$
satisfying $X \cdot \mathrm{divExp}(c) = \exp(c X) - 1$. -/
noncomputable def divExpOne (c : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • c ^ (n + 1)

/-- Definitional formula for `divExpOne`. -/
theorem divExpOne_def (c : R) :
    divExpOne R c = PowerSeries.mk fun n ↦ ((n + 1).factorial : ℚ)⁻¹ • c ^ (n + 1) := rfl

/-- Coefficient of $X^n$ in `divExpOne R c`. -/
@[simp]
theorem coeff_divExpOne (c : R) (n : ℕ) :
    coeff n (divExpOne R c) = ((n + 1).factorial : ℚ)⁻¹ • c ^ (n + 1) :=
  coeff_mk _ _

/-- Constant term of `divExpOne R c` is $c$. -/
@[simp]
theorem constantCoeff_divExpOne (c : R) :
    constantCoeff (divExpOne R c) = c := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_divExpOne]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul]

/-- Constant term of `rescale a (exp R)` is `1`. -/
@[simp]
theorem constantCoeff_rescale_exp (a : R) :
    constantCoeff (rescale a (exp R)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp only [pow_zero, coeff_zero_eq_constantCoeff, constantCoeff_exp, mul_one]

/-- Rescaling `exp R` by `0` gives `1`. -/
theorem rescale_zero_exp : rescale (0 : R) (exp R) = 1 := by
  ext m
  rw [coeff_rescale, coeff_exp, coeff_one]
  split_ifs with hm
  · subst hm
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one]
  · simp only [zero_pow hm, zero_mul]

/-- Fundamental identity $X \cdot \mathrm{divExp}(c) = \exp(c X) - 1$. -/
theorem X_mul_divExpOne (c : R) :
    X * divExpOne R c = rescale c (exp R) - 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_zero_eq_constantCoeff, constantCoeff_rescale_exp,
      map_one, sub_self]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_divExpOne, map_sub, coeff_rescale, coeff_exp, coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), sub_zero, Algebra.smul_def, one_div, mul_comm]

/-- Rescaling an exponential power series to a natural power:
`(rescale a (exp R)) ^ m = rescale ((m : R) * a) (exp R)`. -/
theorem rescale_exp_pow (a : R) (m : ℕ) :
    (rescale a (exp R)) ^ m = rescale ((m : R) * a) (exp R) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, rescale_zero_exp]
  | succ m ih =>
    have harg : ((m + 1 : ℕ) : R) * a = (m : R) * a + a := by
      push_cast
      ring
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add, harg]

end MultiPolyEuler

section MultiPolyEulerField

variable (K : Type*) [Field K] [CharZero K]

/-- Formal exponential generating series of the generalized multi poly-Euler polynomials
$\sum_{n=0}^\infty E_n^{(k)}(x; \alpha, \beta, \gamma) \frac{X^n}{n!} =
\frac{2\,\mathrm{Li}_k(1 - e^{-(\alpha+\beta)X})}{(e^{-\alpha X} + e^{\beta X})^r} e^{r\gamma x X}$
over a characteristic-zero field `K` (where for $a, b, c > 0$, $\alpha = \log a, \beta = \log b,
\gamma = \log c$, and $r = k.\text{length}$). -/
noncomputable def multiPolyEulerSeries (k : List ℤ) (α β γ x : K) : K⟦X⟧ :=
  (2 : K⟦X⟧) *
    ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
    ((rescale (-α) (exp K) + rescale β (exp K)) ^ k.length)⁻¹ *
    rescale (k.length * γ * x) (exp K)

/-- Definitional formula for `multiPolyEulerSeries`. -/
theorem multiPolyEulerSeries_def (k : List ℤ) (α β γ x : K) :
    multiPolyEulerSeries K k α β γ x =
      (2 : K⟦X⟧) *
        ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
        ((rescale (-α) (exp K) + rescale β (exp K)) ^ k.length)⁻¹ *
        rescale (k.length * γ * x) (exp K) := rfl

/-- The denominator $(e^{-\alpha X} + e^{\beta X})^r$ has constant term $2^r \ne 0$. -/
theorem constantCoeff_eulerDenom_ne_zero (r : ℕ) (α β : K) :
    constantCoeff ((rescale (-α) (exp K) + rescale β (exp K)) ^ r) ≠ 0 := by
  simp only [map_pow, map_add, constantCoeff_rescale_exp]
  norm_num

/-- Defining functional equation for `multiPolyEulerSeries`:
$(e^{-\alpha X} + e^{\beta X})^r \cdot \mathcal{E}^{(k)}(x; \alpha, \beta, \gamma; X) =
2\,\mathrm{Li}_k(1 - e^{-(\alpha+\beta)X}) e^{r\gamma x X}$. -/
theorem mul_multiPolyEulerSeries (k : List ℤ) (α β γ x : K) :
    (rescale (-α) (exp K) + rescale β (exp K)) ^ k.length *
      multiPolyEulerSeries K k α β γ x =
      (2 : K⟦X⟧) *
        ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
        rescale (k.length * γ * x) (exp K) := by
  rw [multiPolyEulerSeries_def]
  have hc := constantCoeff_eulerDenom_ne_zero K k.length α β
  calc
    (rescale (-α) (exp K) + rescale β (exp K)) ^ k.length *
        ((2 : K⟦X⟧) *
          ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
          ((rescale (-α) (exp K) + rescale β (exp K)) ^ k.length)⁻¹ *
          rescale (k.length * γ * x) (exp K))
        = (2 : K⟦X⟧) *
            ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
            (((rescale (-α) (exp K) + rescale β (exp K)) ^ k.length)⁻¹ *
              (rescale (-α) (exp K) + rescale β (exp K)) ^ k.length) *
            rescale (k.length * γ * x) (exp K) := by ring
    _ = (2 : K⟦X⟧) *
          ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
          rescale (k.length * γ * x) (exp K) := by
        rw [PowerSeries.inv_mul_cancel _ hc, mul_one]

/-- The $n$-th generalized multi poly-Euler value $E_n^{(k)}(x; \alpha, \beta, \gamma) \in K$. -/
noncomputable def multiPolyEulerVal (k : List ℤ) (α β γ x : K) (n : ℕ) : K :=
  (n.factorial : K) * coeff n (multiPolyEulerSeries K k α β γ x)

/-- Definitional formula for `multiPolyEulerVal`. -/
theorem multiPolyEulerVal_def (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyEulerVal K k α β γ x n =
      (n.factorial : K) * coeff n (multiPolyEulerSeries K k α β γ x) := rfl

/-- Coefficient of $X^n$ in `multiPolyEulerSeries K k α β γ x` in terms of `multiPolyEulerVal`. -/
@[simp]
theorem coeff_multiPolyEulerSeries (k : List ℤ) (α β γ x : K) (n : ℕ) :
    coeff n (multiPolyEulerSeries K k α β γ x) =
      (n.factorial : K)⁻¹ * multiPolyEulerVal K k α β γ x n := by
  rw [multiPolyEulerVal_def, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The $n$-th generalized multi poly-Euler polynomial
$E_n^{(k)}(X; \alpha, \beta, \gamma) \in K[X]$ satisfying `\eqref{prop1}`:
$E_n^{(k)}(X; \alpha, \beta, \gamma) = \sum_{i=0}^n \binom{n}{i} (r\gamma)^{n-i}
E_i^{(k)}(0; \alpha, \beta, 1) X^{n-i}$. -/
noncomputable def multiPolyEulerPoly (k : List ℤ) (α β γ : K) (n : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.monomial (n - i)
      ((n.choose i : K) * (k.length * γ) ^ (n - i) * multiPolyEulerVal K k α β 1 0 i)

/-- Definitional formula for `multiPolyEulerPoly`. -/
theorem multiPolyEulerPoly_def (k : List ℤ) (α β γ : K) (n : ℕ) :
    multiPolyEulerPoly K k α β γ n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.monomial (n - i)
          ((n.choose i : K) * (k.length * γ) ^ (n - i) * multiPolyEulerVal K k α β 1 0 i) := rfl

/-- Real generalized multi poly-Euler polynomial evaluation $E_n^{(k)}(x; a, b, c) \in \mathbb{R}$
for positive real parameters $a, b, c > 0$ (`\eqref{multipolyeuler}`). -/
noncomputable def multiPolyEulerReal (k : List ℤ) (x a b c : ℝ) (n : ℕ) : ℝ :=
  multiPolyEulerVal ℝ k (Real.log a) (Real.log b) (Real.log c) x n

/-- Two-parameter real specialization $E_n^{(k)}(x; a, b) := E_n^{(k)}(x; a, b, e)$
(`\eqref{prop1}`). -/
noncomputable def multiPolyEulerTwoParamReal (k : List ℤ) (x a b : ℝ) (n : ℕ) : ℝ :=
  multiPolyEulerReal k x a b (Real.exp 1) n

/-- Definitional formula for `multiPolyEulerReal`. -/
theorem multiPolyEulerReal_def (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyEulerReal k x a b c n =
      multiPolyEulerVal ℝ k (Real.log a) (Real.log b) (Real.log c) x n := rfl

/-- Definitional formula for `multiPolyEulerTwoParamReal`. -/
theorem multiPolyEulerTwoParamReal_def (k : List ℤ) (x a b : ℝ) (n : ℕ) :
    multiPolyEulerTwoParamReal k x a b n = multiPolyEulerReal k x a b (Real.exp 1) n := rfl

/-- At $c = e$, `multiPolyEulerTwoParamReal k x a b n` simplifies to
`multiPolyEulerVal ℝ k (Real.log a) (Real.log b) 1 x n`. -/
@[simp]
theorem multiPolyEulerTwoParamReal_eq_val (k : List ℤ) (x a b : ℝ) (n : ℕ) :
    multiPolyEulerTwoParamReal k x a b n =
      multiPolyEulerVal ℝ k (Real.log a) (Real.log b) 1 x n := by
  simp [multiPolyEulerTwoParamReal_def, multiPolyEulerReal_def, Real.log_exp]

/-- Exponential factorization of `multiPolyEulerSeries`:
$\mathcal{E}^{(k)}(x; \alpha, \beta, \gamma; X) =
\mathcal{E}^{(k)}(0; \alpha, \beta, 1; X) \cdot \exp(r\gamma x X)$. -/
theorem multiPolyEulerSeries_eq_zero_mul_exp (k : List ℤ) (α β γ x : K) :
    multiPolyEulerSeries K k α β γ x =
      multiPolyEulerSeries K k α β 1 0 * rescale (k.length * γ * x) (exp K) := by
  simp [multiPolyEulerSeries_def, mul_assoc]

/-- Polynomial expansion (`\eqref{prop1}`):
$E_n^{(k)}(x; \alpha, \beta, \gamma) =
\sum_{i=0}^n \binom{n}{i} (r\gamma)^{n-i} E_i^{(k)}(0; \alpha, \beta, 1) x^{n-i}$. -/
theorem multiPolyEulerVal_eq_sum_binomial (k : List ℤ) (α β γ x : K) (n : ℕ) :
    multiPolyEulerVal K k α β γ x n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : K) * (k.length * γ) ^ (n - i) *
          multiPolyEulerVal K k α β 1 0 i * x ^ (n - i) := by
  rw [multiPolyEulerVal_def, multiPolyEulerSeries_eq_zero_mul_exp, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_multiPolyEulerSeries, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast]
  have hch : (n.choose i : K) * (i.factorial : K) * ((n - i).factorial : K) =
      (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  rw [mul_pow, ← hch]
  field_simp [hi0, hni0]

/-- Evaluating `multiPolyEulerPoly K k α β γ n` at `x` recovers
`multiPolyEulerVal K k α β γ x n`. -/
@[simp]
theorem eval_multiPolyEulerPoly (k : List ℤ) (α β γ x : K) (n : ℕ) :
    (multiPolyEulerPoly K k α β γ n).eval x = multiPolyEulerVal K k α β γ x n := by
  rw [multiPolyEulerPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  rw [multiPolyEulerVal_eq_sum_binomial]

/-- Real polynomial expansion (`\eqref{prop1}`):
$E_n^{(k)}(x; a, b, c) = \sum_{i=0}^n \binom{n}{i} (r \log c)^{n-i} E_i^{(k)}(0; a, b) x^{n-i}$. -/
theorem multiPolyEulerReal_eq_sum_binomial (k : List ℤ) (x a b c : ℝ) (n : ℕ) :
    multiPolyEulerReal k x a b c n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((k.length : ℝ) * Real.log c) ^ (n - i) *
          multiPolyEulerTwoParamReal k 0 a b i * x ^ (n - i) := by
  simp only [multiPolyEulerReal_def, multiPolyEulerTwoParamReal_eq_val]
  exact multiPolyEulerVal_eq_sum_binomial ℝ k (Real.log a) (Real.log b) (Real.log c) x n

/-- Appell addition formula (`\eqref{prop4}`):
$E_n^{(k)}(x + y; \alpha, \beta, \gamma) =
\sum_{i=0}^n \binom{n}{i} (r\gamma)^{n-i} E_i^{(k)}(x; \alpha, \beta, \gamma) y^{n-i}$. -/
theorem multiPolyEulerVal_add (k : List ℤ) (α β γ x y : K) (n : ℕ) :
    multiPolyEulerVal K k α β γ (x + y) n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : K) * (k.length * γ) ^ (n - i) *
          multiPolyEulerVal K k α β γ x i * y ^ (n - i) := by
  have hps : multiPolyEulerSeries K k α β γ (x + y) =
      multiPolyEulerSeries K k α β γ x * rescale (k.length * γ * y) (exp K) := by
    have hlin : (k.length : K) * γ * (x + y) =
        (k.length : K) * γ * x + (k.length : K) * γ * y := by ring
    rw [multiPolyEulerSeries_eq_zero_mul_exp, hlin, ← PowerSeries.exp_mul_exp_eq_exp_add,
      ← mul_assoc, ← multiPolyEulerSeries_eq_zero_mul_exp]
  rw [multiPolyEulerVal_def, hps, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_multiPolyEulerSeries, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast]
  have hch : (n.choose i : K) * (i.factorial : K) * ((n - i).factorial : K) =
      (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hi0 : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  rw [mul_pow, ← hch]
  field_simp [hi0, hni0]

/-- Appell derivative identity from Section 1 (line 138):
$\frac{\mathrm{d}}{\mathrm{d}X} E_{n+1}^{(k)}(X; \alpha, \beta, \gamma) =
(n + 1) r \gamma E_n^{(k)}(X; \alpha, \beta, \gamma)$. -/
theorem derivative_multiPolyEulerPoly_succ (k : List ℤ) (α β γ : K) (n : ℕ) :
    Polynomial.derivative (multiPolyEulerPoly K k α β γ (n + 1)) =
      ((n + 1 : K) * (k.length * γ)) • multiPolyEulerPoly K k α β γ n := by
  ext d
  rw [Polynomial.coeff_derivative, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
    multiPolyEulerPoly_def, multiPolyEulerPoly_def,
    ← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply,
    map_sum (Polynomial.lcoeff K (d + 1)), map_sum (Polynomial.lcoeff K d)]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_range_succ]
  split_ifs with h0
  · omega
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub' : n + 1 - i = (n - i) + 1 := by omega
  split_ifs with hd1 hd2 hd3
  · subst hd2
    rw [hsub', pow_succ]
    have hch : ((n + 1).choose i : K) * (((n - i : ℕ) : K) + 1) =
        ((n : K) + 1) * (n.choose i : K) := by
      have hnat : (n + 1).choose i * (n - i + 1) = (n + 1) * n.choose i := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ n + 1)
        have h2 := congrArg (fun m ↦ (n + 1) * m) (Nat.choose_mul_factorial_mul_factorial hle)
        rw [hsub', Nat.factorial_succ (n - i), Nat.factorial_succ n] at h1
        have hprod : 0 < i.factorial * (n - i).factorial :=
          Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (n - i))
        exact Nat.eq_of_mul_eq_mul_right hprod (by linarith)
      have hcast : (((n + 1).choose i * (n - i + 1) : ℕ) : K) =
          (((n + 1) * n.choose i : ℕ) : K) := congrArg Nat.cast hnat
      push_cast at hcast
      exact hcast
    calc
      ((n + 1).choose i : K) * ((k.length * γ) ^ (n - i) * (k.length * γ)) *
          multiPolyEulerVal K k α β 1 0 i * (((n - i : ℕ) : K) + 1)
          = (((n + 1).choose i : K) * (((n - i : ℕ) : K) + 1)) *
              ((k.length * γ) ^ (n - i) * (k.length * γ) *
                multiPolyEulerVal K k α β 1 0 i) := by ring
      _ = (((n : K) + 1) * (n.choose i : K)) *
            ((k.length * γ) ^ (n - i) * (k.length * γ) *
              multiPolyEulerVal K k α β 1 0 i) := by rw [hch]
      _ = ((n + 1 : K) * (k.length * γ)) *
            ((n.choose i : K) * (k.length * γ) ^ (n - i) *
              multiPolyEulerVal K k α β 1 0 i) := by ring
  · omega
  · omega
  · simp only [zero_mul, mul_zero]

/-- Rescaled translation identity (`\eqref{prop2}`): for $\alpha + \beta \ne 0$,
$E_n^{(k)}(x; \alpha, \beta, \gamma) =
(\alpha + \beta)^n E_n^{(k)}\!\left(\frac{x\gamma - \beta}{\alpha + \beta}; 1, 0, 1\right)$. -/
theorem multiPolyEulerVal_eq_rescale_shift (k : List ℤ) {α β : K} (hab : α + β ≠ 0)
    (γ x : K) (n : ℕ) :
    multiPolyEulerVal K k α β γ x n =
      (α + β) ^ n *
        multiPolyEulerVal K k 1 0 1 ((x * γ - β) / (α + β)) n := by
  have hseries :
      multiPolyEulerSeries K k α β γ x =
        rescale (α + β)
          (multiPolyEulerSeries K k 1 0 1 ((x * γ - β) / (α + β))) := by
    have h1 := mul_multiPolyEulerSeries K k α β γ x
    have h2 := congrArg (rescale (α + β))
      (mul_multiPolyEulerSeries K k 1 0 1 ((x * γ - β) / (α + β)))
    have h0sub : constantCoeff (1 - rescale (-(1 + 0 : K)) (exp K)) = 0 := by
      simp only [map_sub, map_one, constantCoeff_rescale_exp, sub_self]
    rw [map_mul, map_mul, map_mul, map_pow, map_add, rescale_rescale, rescale_rescale,
      rescale_subst_of_constantCoeff_zero h0sub, map_sub, map_one, rescale_rescale,
      rescale_rescale] at h2
    have harg : (k.length : K) * 1 * ((x * γ - β) / (α + β)) * (α + β) =
        (k.length : K) * γ * x - (k.length : K) * β := by
      field_simp [hab]
    have hres0 : rescale (0 : K) (exp K) = 1 := rescale_zero_exp (R := K)
    have hneg1 : -(1 + (0 : K)) * (α + β) = -(α + β) := by ring
    have hneg2 : -1 * (α + β) = -(α + β) := by ring
    have hzero : (0 : K) * (α + β) = 0 := by ring
    have hres2 : rescale (α + β) (2 : K⟦X⟧) = (2 : K⟦X⟧) := by
      have h2eq : (2 : K⟦X⟧) = (1 : K⟦X⟧) + (1 : K⟦X⟧) := one_add_one_eq_two.symm
      rw [h2eq, map_add, map_one]
    have hexp_lhs :
        (rescale (-α) (exp K) + rescale β (exp K)) ^ k.length =
          rescale (-(k.length * α)) (exp K) *
            (rescale (α + β) (exp K) + 1) ^ k.length := by
      have hbase : rescale (-α) (exp K) + rescale β (exp K) =
          rescale (-α) (exp K) * (rescale (α + β) (exp K) + 1) := by
        have hba : -α + (α + β) = β := by ring
        rw [mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, hba, add_comm]
      have harg1 : (k.length : K) * (-α) = -(k.length * α) := by ring
      rw [hbase, mul_pow, rescale_exp_pow, harg1]
    have hexp_rhs :
        (rescale (-(α + β)) (exp K) + 1) ^ k.length =
          rescale (-(k.length * (α + β))) (exp K) *
            (rescale (α + β) (exp K) + 1) ^ k.length := by
      have hbase : rescale (-(α + β)) (exp K) + 1 =
          rescale (-(α + β)) (exp K) * (rescale (α + β) (exp K) + 1) := by
        rw [mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, hres0, add_comm]
      have harg2 : (k.length : K) * -(α + β) = -(k.length * (α + β)) := by ring
      rw [hbase, mul_pow, rescale_exp_pow, harg2]
    have h1' : (rescale (α + β) (exp K) + 1) ^ k.length *
        multiPolyEulerSeries K k α β γ x =
        (2 : K⟦X⟧) *
          ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
          rescale (k.length * γ * x + k.length * α) (exp K) := by
      have hmul : rescale (k.length * α) (exp K) *
          ((rescale (-α) (exp K) + rescale β (exp K)) ^ k.length *
            multiPolyEulerSeries K k α β γ x) =
          rescale (k.length * α) (exp K) *
            ((2 : K⟦X⟧) *
              ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              rescale (k.length * γ * x) (exp K)) := congrArg _ h1
      rw [hexp_lhs, ← mul_assoc, ← mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add,
        add_neg_cancel, hres0, one_mul] at hmul
      rw [hmul]
      calc
        rescale (k.length * α) (exp K) *
            ((2 : K⟦X⟧) *
              ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              rescale (k.length * γ * x) (exp K))
            = (2 : K⟦X⟧) *
                ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
                (rescale (k.length * γ * x) (exp K) * rescale (k.length * α) (exp K)) := by
              ring
        _ = (2 : K⟦X⟧) *
              ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              rescale (k.length * γ * x + k.length * α) (exp K) := by
            rw [PowerSeries.exp_mul_exp_eq_exp_add]
    have h2' : (rescale (α + β) (exp K) + 1) ^ k.length *
        rescale (α + β) (multiPolyEulerSeries K k 1 0 1 ((x * γ - β) / (α + β))) =
        (2 : K⟦X⟧) *
          ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
          rescale (k.length * γ * x + k.length * α) (exp K) := by
      rw [hneg1, hneg2, hzero, hres0, harg, hres2, hexp_rhs] at h2
      have hmul : rescale (k.length * (α + β)) (exp K) *
          (rescale (-(k.length * (α + β))) (exp K) *
            (rescale (α + β) (exp K) + 1) ^ k.length *
            rescale (α + β) (multiPolyEulerSeries K k 1 0 1 ((x * γ - β) / (α + β)))) =
          rescale (k.length * (α + β)) (exp K) *
            ((2 : K⟦X⟧) *
              ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              rescale (k.length * γ * x - k.length * β) (exp K)) := congrArg _ h2
      rw [← mul_assoc, ← mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add,
        add_neg_cancel, hres0, one_mul] at hmul
      rw [hmul]
      have hexp_sum : (k.length : K) * γ * x - (k.length : K) * β + (k.length : K) * (α + β) =
          (k.length : K) * γ * x + (k.length : K) * α := by ring
      calc
        rescale (k.length * (α + β)) (exp K) *
            ((2 : K⟦X⟧) *
              ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              rescale (k.length * γ * x - k.length * β) (exp K))
            = (2 : K⟦X⟧) *
                ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
                (rescale (k.length * γ * x - k.length * β) (exp K) *
                  rescale (k.length * (α + β)) (exp K)) := by ring
        _ = (2 : K⟦X⟧) *
              ((multiPolylogTupleSeries K k).subst (1 - rescale (-(α + β)) (exp K))) *
              rescale (k.length * γ * x + k.length * α) (exp K) := by
            rw [PowerSeries.exp_mul_exp_eq_exp_add, hexp_sum]
    have hc : constantCoeff ((rescale (α + β) (exp K) + 1) ^ k.length) ≠ 0 := by
      rw [map_pow, map_add, constantCoeff_rescale_exp, map_one]
      norm_num
    have hinv := PowerSeries.inv_mul_cancel _ hc
    calc
      multiPolyEulerSeries K k α β γ x
          = 1 * multiPolyEulerSeries K k α β γ x := (one_mul _).symm
      _ = (((rescale (α + β) (exp K) + 1) ^ k.length)⁻¹ *
            (rescale (α + β) (exp K) + 1) ^ k.length) *
            multiPolyEulerSeries K k α β γ x := by rw [hinv]
      _ = ((rescale (α + β) (exp K) + 1) ^ k.length)⁻¹ *
            ((rescale (α + β) (exp K) + 1) ^ k.length *
              multiPolyEulerSeries K k α β γ x) := by rw [mul_assoc]
      _ = ((rescale (α + β) (exp K) + 1) ^ k.length)⁻¹ *
            ((rescale (α + β) (exp K) + 1) ^ k.length *
              rescale (α + β)
                (multiPolyEulerSeries K k 1 0 1 ((x * γ - β) / (α + β)))) := by
          rw [h1', h2']
      _ = rescale (α + β)
            (multiPolyEulerSeries K k 1 0 1 ((x * γ - β) / (α + β))) := by
          rw [← mul_assoc, hinv, one_mul]
  rw [multiPolyEulerVal_def, hseries, coeff_rescale, multiPolyEulerVal_def]
  ring

end MultiPolyEulerField

/-! ### 3. Higher-Order Frobenius–Euler Series and Polynomials -/

section FrobeniusEuler

variable (K : Type*) [Field K] [CharZero K]

/-- Formal exponential generating series of the higher-order Frobenius–Euler polynomials
$\sum_{n=0}^\infty H_n^{(s)}(x; \lambda) \frac{X^n}{n!} =
\left(\frac{1 - \lambda}{e^X - \lambda}\right)^s e^{x X}$ (`\eqref{add1}`, line 175). -/
noncomputable def frobeniusEulerSeries (s : ℕ) (lam x : K) : K⟦X⟧ :=
  (C (1 - lam) * (exp K - C lam)⁻¹) ^ s * rescale x (exp K)

/-- Definitional formula for `frobeniusEulerSeries`. -/
theorem frobeniusEulerSeries_def (s : ℕ) (lam x : K) :
    frobeniusEulerSeries K s lam x =
      (C (1 - lam) * (exp K - C lam)⁻¹) ^ s * rescale x (exp K) := rfl

/-- Functional equation $(e^X - \lambda)^s \cdot \mathcal{H}^{(s)}(x; \lambda; X) =
(1 - \lambda)^s e^{x X}$ for $\lambda \ne 1$. -/
theorem mul_frobeniusEulerSeries {lam : K} (hlam : lam ≠ 1) (s : ℕ) (x : K) :
    (exp K - C lam) ^ s * frobeniusEulerSeries K s lam x =
      C ((1 - lam) ^ s) * rescale x (exp K) := by
  rw [frobeniusEulerSeries_def]
  have hc : constantCoeff (exp K - C lam) ≠ 0 := by
    rw [map_sub, constantCoeff_exp, constantCoeff_C]
    exact sub_ne_zero.mpr (Ne.symm hlam)
  calc
    (exp K - C lam) ^ s * ((C (1 - lam) * (exp K - C lam)⁻¹) ^ s * rescale x (exp K))
        = (C (1 - lam) ^ s * rescale x (exp K)) *
            ((exp K - C lam) * (exp K - C lam)⁻¹) ^ s := by
          rw [mul_pow, mul_pow]
          ring
    _ = C ((1 - lam) ^ s) * rescale x (exp K) := by
        rw [PowerSeries.mul_inv_cancel _ hc, one_pow, mul_one, map_pow]

/-- The $n$-th higher-order Frobenius–Euler value $H_n^{(s)}(x; \lambda) \in K$. -/
noncomputable def frobeniusEulerVal (s : ℕ) (lam x : K) (n : ℕ) : K :=
  (n.factorial : K) * coeff n (frobeniusEulerSeries K s lam x)

/-- Definitional formula for `frobeniusEulerVal`. -/
theorem frobeniusEulerVal_def (s : ℕ) (lam x : K) (n : ℕ) :
    frobeniusEulerVal K s lam x n =
      (n.factorial : K) * coeff n (frobeniusEulerSeries K s lam x) := rfl

/-- Coefficient of $X^n$ in `frobeniusEulerSeries K s lam x`. -/
@[simp]
theorem coeff_frobeniusEulerSeries (s : ℕ) (lam x : K) (n : ℕ) :
    coeff n (frobeniusEulerSeries K s lam x) =
      (n.factorial : K)⁻¹ * frobeniusEulerVal K s lam x n := by
  rw [frobeniusEulerVal_def, inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end FrobeniusEuler

end Papers.arxiv_1512_05293
