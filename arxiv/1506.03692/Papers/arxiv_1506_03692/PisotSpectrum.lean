module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1506_03692.Lyapunov

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Pisot Spectrum Criterion (Lemma 6) and Applications to Fully Subtractive and Brun

Formalization of Lemma 6 (lines 409–470) of `arXiv:1506.03692v1`
(*Some monoids of Pisot matrices* by Artur Avila and Vincent Delecroix), together with its
instantiations for ergodic and Bernoulli shift measures on the fully subtractive and Brun cocycles:
1. **Disjoint-Occurrence Matrix Growth**: every nonnegative `GL(d, ℤ)` cocycle product along `n`
   steps containing `k ≥ 1` disjoint occurrences of a strictly positive block `wordGL A w` has
   every entry at least `d ^ (k - 1)`.
2. **Birkhoff Frequency Extraction & Hyperplane Contraction**: from `birkhoffAverage` convergence
   to `μ.real (wordCylinder w) > 0`, extract a linear-density family of disjoint occurrences and
   propagate `projHyperplaneNorm (matCocycle A n x)ᵀ p ≤ δ ^ k` along any `p ∈ limitDomain A D x`.
3. **Lemma 6 (`hasPisotSpectrum_of_word_contraction`, `hasPisotSpectrum_of_word_contraction_sl`)**:
   combine `‖⋀^1 A_n(x)‖₂` exponential growth with `‖⋀^2 A_n(x)‖₂ ≤ C_d * ‖⋀^1 A_n(x)‖₂ * δ ^ k`
   to deduce `γ_1^μ > 0 > γ_2^μ` (`HasPisotSpectrum`).
4. **Fully Subtractive and Brun Pisot Spectrum**: ergodic, Bernoulli, and uniform-Bernoulli Pisot
   spectrum theorems for `fullySubtractiveGL d` (`2 ≤ d`) and `brunGL`.

## Main declarations

* `entry_pow_le_matCocycle`.
* `hasPisotSpectrum_of_word_contraction`, `hasPisotSpectrum_of_word_contraction_sl`.
* `hasPisotSpectrum_fullySubtractive_of_ergodic`,
  `hasPisotSpectrum_fullySubtractive_bernoulli`,
  `hasPisotSpectrum_fullySubtractive_uniform`.
* `hasPisotSpectrum_brun_of_ergodic`, `hasPisotSpectrum_brun_of_five_two`,
  `hasPisotSpectrum_brun_bernoulli`, `hasPisotSpectrum_brun_uniform`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 6 (Lemma 6, lines 409–470).

## Formalization notes

In `pisot_families.tex` (`arXiv:1506.03692v1`), lines 415 and 420 write `‖A^{(i)}‖_{D^{(i)}}`
and `‖A^{(w)}‖_{D^{(w)}}` in place of the transposed cocycle norms `‖B^{(i)}‖_{D^{(i)}} ≤ 1` and
`‖B^{(w)}‖_{D^{(w)}} < 1` used in the proof (line 464), and line 417 writes `on D` where `on Δ` is
intended; our statements use the transposed norms `((A i) : Matrix _ _ ℤ)ᵀ` and `((wordGL A w))ᵀ`
and ergodic measures on `ℕ → α` directly.
-/

public section

namespace Papers.arxiv_1506_03692

open Filter Matrix MeasureTheory Set Topology
open scoped LinearAlgebra.Projectivization Matrix.Norms.Operator

/-! ### 1. Disjoint word occurrences and nonnegative matrix entry growth -/

section MatrixGrowth

private def IsDisjointOccsFrom {α : Type*} (a : ℕ) (w : List α) (x : ℕ → α) (n : ℕ) :
    List ℕ → Prop
  | [] => True
  | p :: rest =>
      a ≤ p ∧ p + w.length ≤ n ∧ (TauCeti.Probability.shift α)^[p] x ∈ wordCylinder w ∧
        IsDisjointOccsFrom (p + w.length) w x n rest

private lemma isDisjointOccsFrom_mono {α : Type*} {a b : ℕ} (hab : a ≤ b)
    (w : List α) (x : ℕ → α) (n : ℕ) (t : List ℕ)
    (ht : IsDisjointOccsFrom b w x n t) : IsDisjointOccsFrom a w x n t := by
  cases t with
  | nil => trivial
  | cons p rest => exact ⟨hab.trans ht.1, ht.2⟩

private lemma isDisjointOccsFrom_of_pairwise {α : Type*} (a : ℕ) (w : List α) (x : ℕ → α)
    (n : ℕ) {t : List ℕ} (ha : ∀ p ∈ t, a ≤ p)
    (hpair : t.Pairwise fun p q ↦ p + w.length ≤ q)
    (hmem : ∀ p ∈ t, p + w.length ≤ n ∧ (TauCeti.Probability.shift α)^[p] x ∈ wordCylinder w) :
    IsDisjointOccsFrom a w x n t := by
  induction t generalizing a with
  | nil => trivial
  | cons p rest ih =>
    have hp_mem := hmem p (List.mem_cons_self)
    have hpair' := List.pairwise_cons.mp hpair
    refine ⟨ha p (List.mem_cons_self), hp_mem.1, hp_mem.2, ?_⟩
    exact ih (p + w.length) hpair'.1 hpair'.2 fun q hq ↦
      hmem q (List.mem_cons_of_mem p hq)

private lemma matCocycle_slice_of_mem_wordCylinder {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) (w : List α) (x : ℕ → α) (p : ℕ)
    (hp : (TauCeti.Probability.shift α)^[p] x ∈ wordCylinder w) :
    matCocycle A w.length ((TauCeti.Probability.shift α)^[p] x) = wordGL A w := by
  rw [matCocycle_eq_wordGL]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  rw [List.getElem_ofFn]
  exact (mem_wordCylinder_iff.mp hp) ⟨i, by simpa using h₁⟩

private lemma glInt_mul_nonneg {d : ℕ} {g₁ g₂ : GL (Fin d) ℤ}
    (h₁ : ∀ i j, 0 ≤ (g₁ : Matrix (Fin d) (Fin d) ℤ) i j)
    (h₂ : ∀ i j, 0 ≤ (g₂ : Matrix (Fin d) (Fin d) ℤ) i j) (i j : Fin d) :
    0 ≤ ((g₁ * g₂ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i j := by
  rw [GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h₁ i k) (h₂ k j)

private lemma glInt_nonneg_matCocycle {α : Type*} {d : ℕ} {A : α → GL (Fin d) ℤ}
    (hAnn : ∀ a i j, 0 ≤ (A a : Matrix (Fin d) (Fin d) ℤ) i j)
    (n : ℕ) (x : ℕ → α) (i j : Fin d) :
    0 ≤ (matCocycle A n x : Matrix (Fin d) (Fin d) ℤ) i j := by
  induction n generalizing x i j with
  | zero =>
    rw [matCocycle_zero, GeneralLinearGroup.coe_one, Matrix.one_apply]
    split_ifs <;> decide
  | succ n ih =>
    rw [matCocycle_succ_left]
    exact glInt_mul_nonneg (hAnn (x 0)) (ih (TauCeti.Probability.shift α x)) i j

private lemma exists_one_le_row_of_glInt_nonneg {d : ℕ} (g : GL (Fin d) ℤ)
    (hg : ∀ i j, 0 ≤ (g : Matrix (Fin d) (Fin d) ℤ) i j) (i : Fin d) :
    ∃ k : Fin d, 1 ≤ (g : Matrix (Fin d) (Fin d) ℤ) i k := by
  have h1 : ((g : Matrix (Fin d) (Fin d) ℤ) *
      ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ)) i i = 1 := by
    rw [← GeneralLinearGroup.coe_mul, mul_inv_cancel, GeneralLinearGroup.coe_one,
      Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  obtain ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset (Fin d)),
      (g : Matrix (Fin d) (Fin d) ℤ) i k *
        ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) k i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin d, (g : Matrix (Fin d) (Fin d) ℤ) i k *
        ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) k i = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hall k hk
    omega
  have hne : (g : Matrix (Fin d) (Fin d) ℤ) i k ≠ 0 := left_ne_zero_of_mul hk
  exact ⟨k, by have := hg i k; omega⟩

private lemma exists_one_le_col_of_glInt_nonneg {d : ℕ} (g : GL (Fin d) ℤ)
    (hg : ∀ i j, 0 ≤ (g : Matrix (Fin d) (Fin d) ℤ) i j) (j : Fin d) :
    ∃ k : Fin d, 1 ≤ (g : Matrix (Fin d) (Fin d) ℤ) k j := by
  have h1 : (((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) *
      (g : Matrix (Fin d) (Fin d) ℤ)) j j = 1 := by
    rw [← GeneralLinearGroup.coe_mul, inv_mul_cancel, GeneralLinearGroup.coe_one,
      Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  obtain ⟨k, _, hk⟩ : ∃ k ∈ (Finset.univ : Finset (Fin d)),
      ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) j k *
        (g : Matrix (Fin d) (Fin d) ℤ) k j ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin d, ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) j k *
        (g : Matrix (Fin d) (Fin d) ℤ) k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hall k hk
    omega
  have hne : (g : Matrix (Fin d) (Fin d) ℤ) k j ≠ 0 := right_ne_zero_of_mul hk
  exact ⟨k, by have := hg k j; omega⟩

private lemma mul_left_one_le_of_isStrictlyPositive {d : ℕ}
    {L M : Matrix (Fin d) (Fin d) ℤ} (hL_nn : ∀ i j, 0 ≤ L i j)
    (hL_row : ∀ i, ∃ k, 1 ≤ L i k) (hM : M.IsStrictlyPositive) (i l : Fin d) :
    1 ≤ (L * M) i l := by
  obtain ⟨k₀, hk₀⟩ := hL_row i
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ (hM a b).le
  have hM_one : 1 ≤ M k₀ l := hM k₀ l
  rw [Matrix.mul_apply]
  have hterm := Finset.single_le_sum (f := fun k ↦ L i k * M k l)
    (fun k _ ↦ mul_nonneg (hL_nn i k) (hM_nn k l)) (Finset.mem_univ k₀)
  exact ((one_mul (1 : ℤ)) ▸ mul_le_mul hk₀ hM_one zero_le_one (zero_le_one.trans hk₀)).trans hterm

private lemma mul_right_one_le_of_nonneg {d : ℕ} {A R : Matrix (Fin d) (Fin d) ℤ}
    (hA_one : ∀ i l, 1 ≤ A i l) (hR_nn : ∀ i j, 0 ≤ R i j)
    (hR_col : ∀ j, ∃ l, 1 ≤ R l j) (i j : Fin d) : 1 ≤ (A * R) i j := by
  obtain ⟨l₀, hl₀⟩ := hR_col j
  rw [Matrix.mul_apply]
  have hterm := Finset.single_le_sum (f := fun l ↦ A i l * R l j)
    (fun l _ ↦ mul_nonneg (zero_le_one.trans (hA_one i l)) (hR_nn l j)) (Finset.mem_univ l₀)
  exact ((one_mul (1 : ℤ)) ▸
    mul_le_mul (hA_one i l₀) hl₀ zero_le_one (zero_le_one.trans (hA_one i l₀))).trans hterm

private lemma entry_pow_le_matCocycle_from {α : Type*} {d : ℕ} {A : α → GL (Fin d) ℤ}
    (hAnn : ∀ a i j, 0 ≤ (A a : Matrix (Fin d) (Fin d) ℤ) i j)
    {w : List α} (hw_pos : (wordGL A w : Matrix (Fin d) (Fin d) ℤ).IsStrictlyPositive)
    (x : ℕ → α) (n : ℕ) (t : List ℕ) :
    ∀ a : ℕ, t ≠ [] → IsDisjointOccsFrom a w x n t →
      ∀ i j : Fin d,
        (d : ℤ) ^ (t.length - 1) ≤
          (matCocycle A (n - a) ((TauCeti.Probability.shift α)^[a] x) :
            Matrix (Fin d) (Fin d) ℤ) i j := by
  induction t with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons p rest ih =>
    intro a _ hocc i j
    rcases hocc with ⟨hap, hpn, hcyl, hrest⟩
    have hsplit : n - a = (p - a) + (w.length + (n - (p + w.length))) := by omega
    let gL := matCocycle A (p - a) ((TauCeti.Probability.shift α)^[a] x)
    let gR := matCocycle A (n - (p + w.length)) ((TauCeti.Probability.shift α)^[p + w.length] x)
    have hmat_eq :
        matCocycle A (n - a) ((TauCeti.Probability.shift α)^[a] x) =
          gL * wordGL A w * gR := by
      have h1 : (TauCeti.Probability.shift α)^[p - a]
          ((TauCeti.Probability.shift α)^[a] x) = (TauCeti.Probability.shift α)^[p] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hap]
      have h2 : (TauCeti.Probability.shift α)^[w.length]
          ((TauCeti.Probability.shift α)^[p] x) =
            (TauCeti.Probability.shift α)^[p + w.length] x := by
        rw [← Function.iterate_add_apply, add_comm]
      rw [hsplit, matCocycle_add, h1, matCocycle_add, h2,
        matCocycle_slice_of_mem_wordCylinder A w x p hcyl, ← mul_assoc]
    rw [hmat_eq, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul]
    have hL_nn : ∀ r c, 0 ≤ (gL : Matrix (Fin d) (Fin d) ℤ) r c :=
      glInt_nonneg_matCocycle hAnn _ _
    have hR_nn : ∀ r c, 0 ≤ (gR : Matrix (Fin d) (Fin d) ℤ) r c :=
      glInt_nonneg_matCocycle hAnn _ _
    have hLW : ∀ r l,
        1 ≤ ((gL : Matrix (Fin d) (Fin d) ℤ) * (wordGL A w : Matrix (Fin d) (Fin d) ℤ)) r l :=
      fun r l ↦ mul_left_one_le_of_isStrictlyPositive hL_nn
        (exists_one_le_row_of_glInt_nonneg gL hL_nn) hw_pos r l
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, pow_zero]
      exact mul_right_one_le_of_nonneg hLW hR_nn (exists_one_le_col_of_glInt_nonneg gR hR_nn) i j
    | cons q tail =>
      have hrest_lb : ∀ l j,
          (d : ℤ) ^ ((q :: tail).length - 1) ≤ (gR : Matrix (Fin d) (Fin d) ℤ) l j :=
        ih (p + w.length) (List.cons_ne_nil q tail) hrest
      have hpow_nn : (0 : ℤ) ≤ (d : ℤ) ^ ((q :: tail).length - 1) :=
        pow_nonneg (Nat.cast_nonneg d) _
      rw [Matrix.mul_apply]
      calc (d : ℤ) ^ ((p :: q :: tail).length - 1)
          = (d : ℤ) * (d : ℤ) ^ ((q :: tail).length - 1) := by
            simp only [List.length_cons, Nat.add_sub_cancel]
            rw [← pow_succ']
        _ = ∑ _l : Fin d, (d : ℤ) ^ ((q :: tail).length - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ l : Fin d,
              ((gL : Matrix (Fin d) (Fin d) ℤ) * (wordGL A w : Matrix (Fin d) (Fin d) ℤ)) i l *
                (gR : Matrix (Fin d) (Fin d) ℤ) l j := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have h1 := hLW i l
            have h2 := hrest_lb l j
            nlinarith

/-- **Nonnegative cocycle entry growth**: if `A : α → GL(d, ℤ)` consists of entrywise nonnegative
matrices and `t` is a nonempty list of disjoint occurrences of a strictly positive block
`wordGL A w` inside `x[0..n-1]`, then every entry of `matCocycle A n x` is at least
`d ^ (t.length - 1)`. -/
theorem entry_pow_le_matCocycle {α : Type*} {d : ℕ} {A : α → GL (Fin d) ℤ}
    (hAnn : ∀ a i j, 0 ≤ (A a : Matrix (Fin d) (Fin d) ℤ) i j)
    {w : List α} (hw_pos : (wordGL A w : Matrix (Fin d) (Fin d) ℤ).IsStrictlyPositive)
    {x : ℕ → α} {n : ℕ} {t : List ℕ} (ht_ne : t ≠ [])
    (ht_pair : t.Pairwise fun p q ↦ p + w.length ≤ q)
    (ht_mem : ∀ p ∈ t,
      p + w.length ≤ n ∧ (TauCeti.Probability.shift α)^[p] x ∈ wordCylinder w)
    (i j : Fin d) :
    (d : ℤ) ^ (t.length - 1) ≤ (matCocycle A n x : Matrix (Fin d) (Fin d) ℤ) i j := by
  have hocc : IsDisjointOccsFrom 0 w x n t :=
    isDisjointOccsFrom_of_pairwise 0 w x n (fun _ _ ↦ Nat.zero_le _) ht_pair ht_mem
  have h := entry_pow_le_matCocycle_from hAnn hw_pos x n t 0 ht_ne hocc i j
  simpa using h

end MatrixGrowth

/-! ### 2. Birkhoff frequency extraction and hyperplane contraction -/

section ContractionBounds

private lemma wordGL_ne_nil_of_isStrictlyPositive {α : Type*} {d : ℕ} (hd : 2 ≤ d)
    (A : α → GL (Fin d) ℤ) {w : List α}
    (hw_pos : (wordGL A w : Matrix (Fin d) (Fin d) ℤ).IsStrictlyPositive) : w ≠ [] := by
  rintro rfl
  have h := hw_pos ⟨0, by omega⟩ ⟨1, by omega⟩
  simp at h

private lemma exists_disjoint_occs_of_birkhoff {α : Type*} (w : List α) (hw : w ≠ [])
    (x : ℕ → α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (htend : Tendsto
      (fun n : ℕ ↦ birkhoffAverage ℝ (TauCeti.Probability.shift α) ((wordCylinder w).indicator 1)
        n x)
      atTop (𝓝 r₀)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ t : List ℕ,
        t ≠ [] ∧
        (t.Pairwise fun p q ↦ p + w.length ≤ q) ∧
        (∀ p ∈ t, p + w.length ≤ n ∧ (TauCeti.Probability.shift α)^[p] x ∈ wordCylinder w) ∧
        (r₀ / (4 * (w.length : ℝ))) * (n : ℝ) ≤ (t.length : ℝ) := by
  classical
  have hm_pos : 0 < w.length := List.length_pos_iff.mpr hw
  have hm_real : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr hm_pos
  have hev_avg : ∀ᶠ n : ℕ in atTop,
      r₀ / 2 ≤ birkhoffAverage ℝ (TauCeti.Probability.shift α)
        ((wordCylinder w).indicator 1) n x :=
    htend.eventually (Ici_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_ge_atTop 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_avg
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (4 * (w.length : ℝ) / r₀)
  refine eventually_atTop.mpr ⟨max (max N₀ N₁) N₂, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_avg := hN₁ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_len : 4 * (w.length : ℝ) / r₀ ≤ (n : ℝ) :=
    hN₂.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  let J : Finset ℕ :=
    (Finset.range n).filter fun i ↦ (TauCeti.Probability.shift α)^[i] x ∈ wordCylinder w
  have havg_eq :
      birkhoffAverage ℝ (TauCeti.Probability.shift α) ((wordCylinder w).indicator 1) n x =
        (J.card : ℝ) / (n : ℝ) := by
    change (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (wordCylinder w).indicator (fun _ ↦ (1 : ℝ)) ((TauCeti.Probability.shift α)^[i] x) = _
    rw [div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs <;> simp
  rw [havg_eq, le_div_iff₀ hn_pos] at hn_avg
  let I : Finset ℕ := J.filter fun i ↦ i + w.length ≤ n
  have hJ_sub : J ⊆ I ∪ Finset.Ico (n - w.length) n := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    have hi_lt : i < n := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    by_cases hle : i + w.length ≤ n
    · exact Or.inl ⟨hi, hle⟩
    · exact Or.inr ⟨by omega, hi_lt⟩
  have hcard_le : J.card ≤ I.card + w.length := by
    have h1 := (Finset.card_le_card hJ_sub).trans (Finset.card_union_le _ _)
    have h2 : (Finset.Ico (n - w.length) n).card ≤ w.length := by
      rw [Nat.card_Ico]; omega
    exact h1.trans (Nat.add_le_add_left h2 _)
  have hI_real : (r₀ / 4) * (n : ℝ) ≤ (I.card : ℝ) := by
    have hm_le_rn : (w.length : ℝ) ≤ (r₀ / 4) * (n : ℝ) := by
      have h := (div_le_iff₀ hr₀).mp hn_len
      linarith
    have hJ_le : (J.card : ℝ) ≤ (I.card : ℝ) + (w.length : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hfiber : ∑ r : Fin w.length, (I.filter fun i ↦ i % w.length = r.1).card = I.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun i : ℕ ↦ (⟨i % w.length, Nat.mod_lt i hm_pos⟩ : Fin w.length))
      (s := I) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    have hr_eq : ∀ r : Fin w.length,
        I.filter (fun i ↦ i % w.length = r.1) =
          I.filter (fun i ↦ (⟨i % w.length, Nat.mod_lt i hm_pos⟩ : Fin w.length) = r) :=
      fun r ↦ by ext i; simp [Fin.ext_iff]
    simp_rw [hr_eq]
    exact h.symm
  have hex_r : ∃ r : Fin w.length, I.card ≤ w.length * (I.filter fun i ↦ i % w.length = r.1).card :=
    by
    by_contra hall; push Not at hall
    have hsum_lt :
        ∑ r : Fin w.length, w.length * (I.filter fun i ↦ i % w.length = r.1).card <
          ∑ _r : Fin w.length, I.card :=
      Finset.sum_lt_sum (fun r _ ↦ (hall r).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hall _⟩
    rw [← Finset.mul_sum, hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨r, hr⟩ := hex_r
  let S : Finset ℕ := I.filter fun i ↦ i % w.length = r.1
  let t : List ℕ := S.sort (· ≤ ·)
  have ht_len : t.length = S.card := Finset.length_sort _
  have ht_real : (r₀ / (4 * (w.length : ℝ))) * (n : ℝ) ≤ (t.length : ℝ) := by
    rw [ht_len]
    have hm_S : (I.card : ℝ) ≤ (w.length : ℝ) * (S.card : ℝ) := by exact_mod_cast hr
    have h2 : (r₀ / (4 * (w.length : ℝ))) * (n : ℝ) = ((r₀ / 4) * (n : ℝ)) / (w.length : ℝ) := by
      ring
    rw [h2, div_le_iff₀ hm_real]
    linarith
  have ht_pos : 1 ≤ t.length := by
    have h1 : (1 : ℝ) ≤ (r₀ / (4 * (w.length : ℝ))) * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hn_len
        (div_nonneg hr₀.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hm_real.le))
      have hcancel : (r₀ / (4 * (w.length : ℝ))) * (4 * (w.length : ℝ) / r₀) = 1 := by
        field_simp [hr₀.ne', hm_real.ne']
      rwa [hcancel] at h
    have h2 : (1 : ℝ) ≤ (t.length : ℝ) := h1.trans ht_real
    exact_mod_cast h2
  have ht_ne : t ≠ [] := List.length_pos_iff.mp (by omega)
  have ht_mem : ∀ p ∈ t,
      p + w.length ≤ n ∧ (TauCeti.Probability.shift α)^[p] x ∈ wordCylinder w := fun p hp ↦ by
    rw [Finset.mem_sort] at hp
    have hpI := (Finset.mem_filter.mp hp).1
    exact ⟨(Finset.mem_filter.mp hpI).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hpI).1).2⟩
  have ht_pair : t.Pairwise fun p q ↦ p + w.length ≤ q := by
    have hsort := (Finset.pairwise_sort S (· ≤ ·)).and
      (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·)))
    refine hsort.imp_of_mem fun {p q} hp hq ⟨hpq_le, hpq_ne⟩ ↦ ?_
    rw [Finset.mem_sort] at hp hq
    have hp_mod : p % w.length = r.1 := (Finset.mem_filter.mp hp).2
    have hq_mod : q % w.length = r.1 := (Finset.mem_filter.mp hq).2
    have hdp := Nat.div_add_mod p w.length
    have hdq := Nat.div_add_mod q w.length
    have hlt : p < q := lt_of_le_of_ne hpq_le hpq_ne
    have hdiv_lt : p / w.length < q / w.length := by
      by_contra hge; push Not at hge
      have hmul : w.length * (q / w.length) ≤ w.length * (p / w.length) :=
        Nat.mul_le_mul_left _ hge
      omega
    have hmul_le : w.length * (p / w.length + 1) ≤ w.length * (q / w.length) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hdiv_lt)
    rw [mul_add, mul_one] at hmul_le
    omega
  exact ⟨t, ht_ne, ht_pair, ht_mem, ht_real⟩

private noncomputable def shiftedPoint {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ)
    (x : ℕ → α) (a : ℕ) (p : ℙ ℝ (Fin d → ℝ)) : ℙ ℝ (Fin d → ℝ) :=
  glIntAct (matCocycle A a x)⁻¹ p

private lemma shiftedPoint_mem_cocycleDomain {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ)
    {D : Set (ℙ ℝ (Fin d → ℝ))} {x : ℕ → α} {p : ℙ ℝ (Fin d → ℝ)}
    (hp : p ∈ limitDomain A D x) (a m : ℕ) :
    shiftedPoint A x a p ∈ cocycleDomain A D m ((TauCeti.Probability.shift α)^[a] x) := by
  have hp_am : p ∈ cocycleDomain A D (a + m) x := (mem_limitDomain_iff.mp hp) (a + m)
  rw [cocycleDomain_add] at hp_am
  obtain ⟨q, hq, hqp⟩ := hp_am
  dsimp only [shiftedPoint]
  rwa [← hqp, glIntAct_inv_apply]

private lemma shiftedPoint_step {α : Type*} {d : ℕ} (A : α → GL (Fin d) ℤ)
    (x : ℕ → α) (p : ℙ ℝ (Fin d → ℝ)) {a b : ℕ} (hab : a ≤ b) :
    glIntAct (matCocycle A (b - a) ((TauCeti.Probability.shift α)^[a] x))
        (shiftedPoint A x b p) =
      shiftedPoint A x a p := by
  dsimp only [shiftedPoint]
  rw [← glIntAct_mul]
  congr 1
  have hmul : matCocycle A b x =
      matCocycle A a x * matCocycle A (b - a) ((TauCeti.Probability.shift α)^[a] x) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hab, matCocycle_add]
  rw [hmul, _root_.mul_inv_rev, mul_inv_cancel_left]

private lemma projHyperplaneNorm_shifted_le_one {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D)
    (hB : ∀ i : α,
      projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (A i) '' D) ≤ 1)
    (x : ℕ → α) {p : ℙ ℝ (Fin d → ℝ)} (hp : p ∈ limitDomain A D x)
    (a b : ℕ) :
    projHyperplaneNorm
        ((matCocycle A (b - a) ((TauCeti.Probability.shift α)^[a] x) :
          Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (shiftedPoint A x a p) ≤ 1 := by
  exact (projHyperplaneNorm_le_projSetNorm
    (shiftedPoint_mem_cocycleDomain A hp a (b - a))).trans
    (projSetNorm_transpose_matCocycle_le_one A hD hB ((TauCeti.Probability.shift α)^[a] x)
      (b - a))

private lemma projHyperplaneNorm_shifted_submultiplicative {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) (x : ℕ → α) (p : ℙ ℝ (Fin d → ℝ))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    projHyperplaneNorm
        ((matCocycle A (c - a) ((TauCeti.Probability.shift α)^[a] x) :
          Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (shiftedPoint A x a p) ≤
      projHyperplaneNorm
          ((matCocycle A (c - b) ((TauCeti.Probability.shift α)^[b] x) :
            Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
          (shiftedPoint A x b p) *
        projHyperplaneNorm
          ((matCocycle A (b - a) ((TauCeti.Probability.shift α)^[a] x) :
            Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
          (shiftedPoint A x a p) := by
  let g₁ := matCocycle A (b - a) ((TauCeti.Probability.shift α)^[a] x)
  let g₂ := matCocycle A (c - b) ((TauCeti.Probability.shift α)^[b] x)
  have hsplit : c - a = (b - a) + (c - b) := by omega
  have hshift : (TauCeti.Probability.shift α)^[b - a]
      ((TauCeti.Probability.shift α)^[a] x) = (TauCeti.Probability.shift α)^[b] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
  have hmul : matCocycle A (c - a) ((TauCeti.Probability.shift α)^[a] x) = g₁ * g₂ := by
    rw [hsplit, matCocycle_add, hshift]
  have hT :
      ((matCocycle A (c - a) ((TauCeti.Probability.shift α)^[a] x) :
        Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ =
        ((g₂ : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ *
          ((g₁ : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
    rw [hmul, GeneralLinearGroup.coe_mul]
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  rw [hT, ← shiftedPoint_step A x p hab]
  exact projHyperplaneNorm_mul_transpose_le _ g₁ (shiftedPoint A x b p)

private lemma projHyperplaneNorm_shifted_le_pow {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D)
    (hB : ∀ i : α,
      projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (A i) '' D) ≤ 1)
    (w : List α) (x : ℕ → α) {p : ℙ ℝ (Fin d → ℝ)} (hp : p ∈ limitDomain A D x)
    (n : ℕ) (t : List ℕ) :
    let δ : ℝ := max (1 / 2)
      (projSetNorm ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (wordDomain A D w))
    ∀ a : ℕ, a ≤ n → IsDisjointOccsFrom a w x n t →
      projHyperplaneNorm
          ((matCocycle A (n - a) ((TauCeti.Probability.shift α)^[a] x) :
            Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
          (shiftedPoint A x a p) ≤ δ ^ t.length := by
  intro δ
  induction t with
  | nil =>
    intro a _ _
    simpa only [List.length_nil, pow_zero] using
      projHyperplaneNorm_shifted_le_one A hD hB x hp a n
  | cons r rest ih =>
    intro a _ ⟨har, hrn, hcyl, hrest⟩
    have hsub₁ := projHyperplaneNorm_shifted_submultiplicative A x p (c := n) har (by omega)
    have har_le1 := projHyperplaneNorm_shifted_le_one A hD hB x hp a r
    have hstep1 :
        projHyperplaneNorm
            ((matCocycle A (n - a) ((TauCeti.Probability.shift α)^[a] x) :
              Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
            (shiftedPoint A x a p) ≤
          projHyperplaneNorm
            ((matCocycle A (n - r) ((TauCeti.Probability.shift α)^[r] x) :
              Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
            (shiftedPoint A x r p) :=
      hsub₁.trans ((mul_le_mul_of_nonneg_left har_le1 (projHyperplaneNorm_nonneg _ _)).trans_eq
        (mul_one _))
    have hsub₂ := projHyperplaneNorm_shifted_submultiplicative A x p
      (show r ≤ r + w.length by omega) hrn
    have hword_mem : shiftedPoint A x r p ∈ wordDomain A D w := by
      have h := shiftedPoint_mem_cocycleDomain A hp r w.length
      rw [cocycleDomain_def, matCocycle_slice_of_mem_wordCylinder A w x r hcyl] at h
      rwa [wordDomain_def]
    have hword_le :
        projHyperplaneNorm
            ((matCocycle A ((r + w.length) - r) ((TauCeti.Probability.shift α)^[r] x) :
              Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
            (shiftedPoint A x r p) ≤ δ := by
      rw [Nat.add_sub_cancel_left, matCocycle_slice_of_mem_wordCylinder A w x r hcyl]
      exact (projHyperplaneNorm_le_projSetNorm hword_mem).trans (le_max_right _ _)
    have hrest_le := ih (r + w.length) hrn hrest
    have hδ_nn : 0 ≤ δ := le_trans (by norm_num) (le_max_left _ _)
    have hstep2 := hsub₂.trans (mul_le_mul hrest_le hword_le (projHyperplaneNorm_nonneg _ _)
      (pow_nonneg hδ_nn _))
    rw [List.length_cons, pow_succ]
    exact hstep1.trans hstep2

end ContractionBounds

/-! ### 3. Main Pisot spectrum criterion (Lemma 6) -/

section LemmaSix

private lemma norm_exteriorPower_one_map_glInt_ge {d : ℕ} (hd : 1 ≤ d) (g : GL (Fin d) ℤ)
    {C : ℤ} (hC : 0 ≤ C) (hg : ∀ i j : Fin d, C ≤ (g : Matrix (Fin d) (Fin d) ℤ) i j) :
    (d : ℝ) * (C : ℝ) ≤
      √(d : ℝ) *
        ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1
          (Matrix.toEuclideanLin
            ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ := by
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  have hi₀ : Fin d := ⟨0, hd⟩
  have hrow : (d : ℝ) * (C : ℝ) ≤ ∑ j : Fin d, ‖M hi₀ j‖ := by
    have hsum : (d : ℝ) * (C : ℝ) = ∑ _j : Fin d, (C : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hMij : M hi₀ j = ((g : Matrix (Fin d) (Fin d) ℤ) hi₀ j : ℝ) := rfl
    rw [hMij, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hC.trans (hg hi₀ j))]
    exact_mod_cast hg hi₀ j
  have hnorm_M : (d : ℝ) * (C : ℝ) ≤ ‖M‖ := by
    rw [linfty_opNorm_def]
    have _ : Nonempty (Fin d) := ⟨hi₀⟩
    have hsup : ∑ j : Fin d, ‖M hi₀ j‖₊ ≤
        Finset.univ.sup fun i : Fin d ↦ ∑ j : Fin d, ‖M i j‖₊ :=
      Finset.le_sup (f := fun i : Fin d ↦ ∑ j : Fin d, ‖M i j‖₊) (Finset.mem_univ hi₀)
    have hsum_eq : ∑ j : Fin d, ‖M hi₀ j‖ = ((∑ j : Fin d, ‖M hi₀ j‖₊ : NNReal) : ℝ) := by
      rw [NNReal.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (coe_nnNorm (M hi₀ j)).symm
    exact hrow.trans (hsum_eq ▸ (by exact_mod_cast hsup))
  have hclm := linfty_opNorm_le_sqrt_mul_toEuclideanCLM M
  have hext : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) M‖ =
      ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1 (Matrix.toEuclideanLin M))‖ := by
    rw [norm_exteriorPower_map_one_eq hd M.toEuclideanLin]
    rfl
  rw [← hext]
  exact hnorm_M.trans hclm

private lemma log_div_le_of_mul_pow_le {N2 C N1 δ c : ℝ} {n t : ℕ}
    (hN2 : 0 < N2) (hC : 0 < C) (hN1 : 0 < N1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : 0 < n) (ht : c * (n : ℝ) ≤ (t : ℝ)) (hbound : N2 ≤ C * N1 * δ ^ t) :
    Real.log N2 / (n : ℝ) ≤ Real.log C / (n : ℝ) + Real.log N1 / (n : ℝ) + c * Real.log δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog := Real.log_le_log hN2 hbound
  rw [Real.log_mul (mul_pos hC hN1).ne' (pow_pos hδ0 _).ne',
    Real.log_mul hC.ne' hN1.ne', Real.log_pow] at hlog
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
  have hδ_mul : (t : ℝ) * Real.log δ ≤ (c * (n : ℝ)) * Real.log δ :=
    mul_le_mul_of_nonpos_right ht hlogδ
  have hlog' : Real.log N2 ≤ Real.log C + Real.log N1 + (c * (n : ℝ)) * Real.log δ :=
    hlog.trans (by linarith)
  have hdiv := div_le_div_of_nonneg_right hlog' hn_pos.le
  have hdiv_eq :
      (Real.log C + Real.log N1 + c * (n : ℝ) * Real.log δ) / (n : ℝ) =
        Real.log C / (n : ℝ) + Real.log N1 / (n : ℝ) + c * Real.log δ := by
    field_simp [hn_pos.ne']
  exact hdiv.trans_eq hdiv_eq

private lemma log_div_ge_of_pow_le_sqrt_mul {N1 d c : ℝ} {n t : ℕ}
    (hd : 1 < d) (hN1 : 0 < N1) (hn : 0 < n) (ht : c * (n : ℝ) ≤ (t : ℝ))
    (hbound : d ^ t ≤ √d * N1) :
    c * Real.log d - Real.log √d / (n : ℝ) ≤ Real.log N1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : 0 < √d := Real.sqrt_pos.mpr (by linarith)
  have hlogd : 0 < Real.log d := Real.log_pos hd
  have hlog := Real.log_le_log (pow_pos (by linarith) _) hbound
  rw [Real.log_pow, Real.log_mul hsqrt.ne' hN1.ne'] at hlog
  have hc_le : c * (n : ℝ) * Real.log d ≤ (t : ℝ) * Real.log d :=
    mul_le_mul_of_nonneg_right ht hlogd.le
  have hdiv := div_le_div_of_nonneg_right (hc_le.trans hlog) hn_pos.le
  have h1 : (c * (n : ℝ) * Real.log d) / (n : ℝ) = c * Real.log d := by
    field_simp [hn_pos.ne']
  rw [h1, add_div] at hdiv
  linarith

private lemma lyapunovExponent_zero_pos_of_word_contraction {α : Type*} [MeasurableSpace α]
    {d : ℕ} (hd : 2 ≤ d) (A : α → GL (Fin d) ℤ)
    (hAnn : ∀ a i j, 0 ≤ (A a : Matrix (Fin d) (Fin d) ℤ) i j)
    {μ : Measure (ℕ → α)} (w : List α) (hw_ne : w ≠ []) (r₀ : ℝ) (hr₀_pos : 0 < r₀)
    (hw_pos : (wordGL A w : Matrix (Fin d) (Fin d) ℤ).IsStrictlyPositive)
    (x : ℕ → α)
    (hx1 : Tendsto
      (fun n : ℕ ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1
          (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ /
          (n : ℝ))
      atTop (𝓝 (lyapunovExponentSum A μ 1)))
    (hxB : Tendsto
      (fun n : ℕ ↦
        birkhoffAverage ℝ (TauCeti.Probability.shift α) ((wordCylinder w).indicator 1) n x)
      atTop (𝓝 r₀)) :
    0 < lyapunovExponent A μ ⟨0, by omega⟩ := by
  have hm_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hw_ne)
  let c : ℝ := r₀ / (4 * (w.length : ℝ))
  have hc_pos : 0 < c := div_pos hr₀_pos (mul_pos (by norm_num) hm_pos)
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hev_occ := exists_disjoint_occs_of_birkhoff w hw_ne x hr₀_pos hxB
  have hev_both := hev_occ.and (eventually_ge_atTop 1)
  rw [lyapunovExponent_zero (by omega)]
  have hpt : ∀ᶠ n : ℕ in atTop,
      c * Real.log (d : ℝ) - Real.log √(d : ℝ) / (n : ℝ) ≤
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1
          (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ /
          (n : ℝ) := by
    filter_upwards [hev_both] with n ⟨⟨t, ht_ne, ht_pair, ht_mem, ht_real⟩, hn1⟩
    have hlen_pos : 1 ≤ t.length := List.length_pos_iff.mpr ht_ne
    have hentry := entry_pow_le_matCocycle hAnn hw_pos ht_ne ht_pair ht_mem
    have hC_nn : (0 : ℤ) ≤ (d : ℤ) ^ (t.length - 1) := pow_nonneg (Nat.cast_nonneg d) _
    have hnorm_ge := norm_exteriorPower_one_map_glInt_ge (by omega : 1 ≤ d)
      (matCocycle A n x) hC_nn hentry
    have hpow_eq : (d : ℝ) * (((d : ℤ) ^ (t.length - 1) : ℤ) : ℝ) = (d : ℝ) ^ t.length := by
      push_cast
      have ht1 : t.length = (t.length - 1) + 1 := (Nat.sub_add_cancel hlen_pos).symm
      conv_rhs => rw [ht1, pow_succ']
    rw [hpow_eq] at hnorm_ge
    exact log_div_ge_of_pow_le_sqrt_mul (by linarith)
      (norm_exteriorPower_map_glInt_pos (by omega : 1 ≤ d) (matCocycle A n x))
      hn1 ht_real hnorm_ge
  have hlhs_tend : Tendsto (fun n : ℕ ↦ c * Real.log (d : ℝ) - Real.log √(d : ℝ) / (n : ℝ))
      atTop (𝓝 (c * Real.log (d : ℝ))) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log √(d : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := c * Real.log (d : ℝ))).sub h0
  exact lt_of_lt_of_le (mul_pos hc_pos hlogd_pos) (le_of_tendsto_of_tendsto hlhs_tend hx1 hpt)

private lemma lyapunovExponent_one_neg_of_word_contraction {α : Type*} [MeasurableSpace α]
    {d : ℕ} (hd : 2 ≤ d)
    (A : α → GL (Fin d) ℤ) {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D)
    (hB : ∀ i : α,
      projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (A i) '' D) ≤ 1)
    {μ : Measure (ℕ → α)} (w : List α) (hw_ne : w ≠ []) (r₀ : ℝ) (hr₀_pos : 0 < r₀)
    (hw_lt : projSetNorm ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain A D w) < 1)
    (x : ℕ → α) {p : ℙ ℝ (Fin d → ℝ)} (hp_lim : p ∈ limitDomain A D x)
    (hx1 : Tendsto
      (fun n : ℕ ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1
          (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ /
          (n : ℝ))
      atTop (𝓝 (lyapunovExponentSum A μ 1)))
    (hx2 : Tendsto
      (fun n : ℕ ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map 2
          (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ /
          (n : ℝ))
      atTop (𝓝 (lyapunovExponentSum A μ 2)))
    (hxB : Tendsto
      (fun n : ℕ ↦
        birkhoffAverage ℝ (TauCeti.Probability.shift α) ((wordCylinder w).indicator 1) n x)
      atTop (𝓝 r₀)) :
    lyapunovExponent A μ ⟨1, by omega⟩ < 0 := by
  have hm_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hw_ne)
  let c : ℝ := r₀ / (4 * (w.length : ℝ))
  have hc_pos : 0 < c := div_pos hr₀_pos (mul_pos (by norm_num) hm_pos)
  let δ : ℝ := max (1 / 2)
    (projSetNorm ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain A D w))
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ_lt : δ < 1 := max_lt (by norm_num) hw_lt
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ_pos hδ_lt
  let C : ℝ := √(d.choose 2 : ℝ) * √(d : ℝ)
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hC_pos : 0 < C := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hd))
    hsqrt_pos
  have hev_occ := exists_disjoint_occs_of_birkhoff w hw_ne x hr₀_pos hxB
  have hev_both := hev_occ.and (eventually_ge_atTop 1)
  rw [lyapunovExponent_def]
  have hpt : ∀ᶠ n : ℕ in atTop,
      Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map 2
        (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ / (n : ℝ) ≤
        Real.log C / (n : ℝ) +
          Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1
            (Matrix.toEuclideanLin
              ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ /
            (n : ℝ) +
          c * Real.log δ := by
    filter_upwards [hev_both] with n ⟨⟨t, _, ht_pair, ht_mem, ht_real⟩, hn1⟩
    let B : Matrix (Fin d) (Fin d) ℝ :=
      ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
    have hocc : IsDisjointOccsFrom 0 w x n t :=
      isDisjointOccsFrom_of_pairwise 0 w x n (fun _ _ ↦ Nat.zero_le _) ht_pair ht_mem
    have hproj_le := projHyperplaneNorm_shifted_le_pow A hD hB w x hp_lim n t 0
      (Nat.zero_le n) hocc
    have hB_eq : B = ((matCocycle A (n - 0) ((TauCeti.Probability.shift α)^[0] x) :
        Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by simp [B]
    have hp_eq : shiftedPoint A x 0 p = p := by simp [shiftedPoint]
    rw [← hB_eq, hp_eq, projHyperplaneNorm_def] at hproj_le
    have hwedge := norm_exteriorPower_two_le_mul_dualHyperplaneNorm (by omega : 1 ≤ d) B
      p.rep_ne_zero
    have hLHS : ‖LinearMap.toContinuousLinearMap (exteriorPower.map 2
        (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ =
        ‖LinearMap.toContinuousLinearMap (exteriorPower.map 2 (Matrix.toEuclideanLin B))‖ := by
      simpa only [B] using (norm_exteriorPower_map_transpose 2 _).symm
    have hRHS1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖ =
        ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1
          (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) B‖
          = ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1 B.toEuclideanLin)‖ := by
              rw [norm_exteriorPower_map_one_eq (by omega : 1 ≤ d) B.toEuclideanLin]; rfl
        _ = _ := by simpa only [B] using norm_exteriorPower_map_transpose 1 _
    have hN1_pos := norm_exteriorPower_map_glInt_pos (by omega : 1 ≤ d) (matCocycle A n x)
    have hN2_pos := norm_exteriorPower_map_glInt_pos hd (matCocycle A n x)
    have hbound :
        ‖LinearMap.toContinuousLinearMap (exteriorPower.map 2 (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ ≤
          C * ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1 (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ *
            δ ^ t.length := by
      rw [hLHS]
      refine hwedge.trans ?_
      rw [hRHS1]
      exact mul_le_mul_of_nonneg_left hproj_le (mul_nonneg hC_pos.le hN1_pos.le)
    exact log_div_le_of_mul_pow_le hN2_pos hC_pos hN1_pos hδ_pos hδ_lt.le hn1 ht_real hbound
  have hrhs_tend :
      Tendsto
        (fun n : ℕ ↦
          Real.log C / (n : ℝ) +
            Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map 1
              (Matrix.toEuclideanLin
                ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map
                  (Int.cast : ℤ → ℝ))))‖ / (n : ℝ) +
            c * Real.log δ)
        atTop (𝓝 (lyapunovExponentSum A μ 1 + c * Real.log δ)) := by
    have hC_tend : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((hC_tend.add hx1).add tendsto_const_nhds)
  have hle := le_of_tendsto_of_tendsto hx2 hrhs_tend hpt
  have hcδ_neg : c * Real.log δ < 0 := mul_neg_of_pos_of_neg hc_pos hlogδ_neg
  linarith

/-- **Pisot spectrum criterion for nonnegative cocycles** (`arXiv:1506.03692v1`, Lemma 6,
generalized uniformly to `GL(d, ℤ)`): if `A : α → GL(d, ℤ)` consists of
entrywise nonnegative matrices, `D` is adapted with `‖(A i)ᵀ‖_{A i '' D} ≤ 1` for all `i`, and an
ergodic log-integrable shift-invariant probability measure `μ` assigns positive measure to a
cylinder `[w]` with strictly positive `wordGL A w` and strict contraction
`‖(wordGL A w)ᵀ‖_{D^{(w)}} < 1`, then `γ_1^μ > 0 > γ_2^μ`. -/
theorem hasPisotSpectrum_of_word_contraction {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} (hd : 2 ≤ d) (A : α → GL (Fin d) ℤ)
    (hAnn : ∀ a i j, 0 ≤ (A a : Matrix (Fin d) (Fin d) ℤ) i j)
    {D : Set (ℙ ℝ (Fin d → ℝ))} (hD : IsAdapted A D)
    (hB : ∀ i : α,
      projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (A i) '' D) ≤ 1)
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (herg : Ergodic (TauCeti.Probability.shift α) μ)
    (hint : IsCocycleLogIntegrable A μ)
    (w : List α) (hμ_pos : 0 < μ (wordCylinder w))
    (hw_pos : (wordGL A w : Matrix (Fin d) (Fin d) ℤ).IsStrictlyPositive)
    (hw_lt : projSetNorm ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain A D w) < 1) :
    HasPisotSpectrum hd A μ := by
  have hw_ne : w ≠ [] := wordGL_ne_nil_of_isStrictlyPositive hd A hw_pos
  have hr₀_pos : 0 < μ.real (wordCylinder w) := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
  have hae1 := ae_tendsto_log_norm_exteriorPower_div (by omega : 1 ≤ d) herg hint
  have hae2 := ae_tendsto_log_norm_exteriorPower_div hd herg hint
  have haeB := herg.ae_tendsto_birkhoffAverage_indicator_prob (measurableSet_wordCylinder w)
  obtain ⟨x, ⟨hx1, hx2⟩, hxB⟩ := (hae1.and hae2 |>.and haeB).exists
  obtain ⟨p, hp_lim⟩ := hD.limitDomain_nonempty x
  exact hasPisotSpectrum_def hd A μ |>.mpr
    ⟨lyapunovExponent_zero_pos_of_word_contraction hd A hAnn w hw_ne _ hr₀_pos hw_pos x hx1 hxB,
     lyapunovExponent_one_neg_of_word_contraction hd A hD hB w hw_ne _ hr₀_pos hw_lt x hp_lim
       hx1 hx2 hxB⟩

/-- **Lemma 6 (`SL(d, ℤ)` form)** (`arXiv:1506.03692v1`, lines 409–423):
for an entrywise nonnegative cocycle `A : α → SL(d, ℤ)` (`2 ≤ d`), adapted domain `D` with
`‖(A i)ᵀ‖_{A i '' D} ≤ 1`, and an ergodic log-integrable probability measure `μ` assigning positive
measure to a cylinder `[w]` with strictly positive `wordGL (fun i ↦ (A i).toGL) w` and strict
contraction `‖(wordGL _ w)ᵀ‖_{D^{(w)}} < 1`, the cocycle has Pisot spectrum `γ_1^μ > 0 > γ_2^μ`. -/
theorem hasPisotSpectrum_of_word_contraction_sl {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} (hd : 2 ≤ d)
    (A : α → SpecialLinearGroup (Fin d) ℤ)
    (hAnn : ∀ a i j, 0 ≤ (A a : Matrix (Fin d) (Fin d) ℤ) i j)
    {D : Set (ℙ ℝ (Fin d → ℝ))}
    (hD : IsAdapted (fun i ↦ SpecialLinearGroup.toGL (A i)) D)
    (hB : ∀ i : α,
      projSetNorm ((A i : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (SpecialLinearGroup.toGL (A i)) '' D) ≤ 1)
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (herg : Ergodic (TauCeti.Probability.shift α) μ)
    (hint : IsCocycleLogIntegrable (fun i ↦ SpecialLinearGroup.toGL (A i)) μ)
    (w : List α) (hμ_pos : 0 < μ (wordCylinder w))
    (hw_pos : (wordGL (fun i ↦ SpecialLinearGroup.toGL (A i)) w :
      Matrix (Fin d) (Fin d) ℤ).IsStrictlyPositive)
    (hw_lt : projSetNorm
      ((wordGL (fun i ↦ SpecialLinearGroup.toGL (A i)) w :
        Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain (fun i ↦ SpecialLinearGroup.toGL (A i)) D w) < 1) :
    HasPisotSpectrum hd (fun i ↦ SpecialLinearGroup.toGL (A i)) μ :=
  hasPisotSpectrum_of_word_contraction hd _ hAnn hD hB herg hint w hμ_pos hw_pos hw_lt

end LemmaSix

/-! ### 4. Pisot spectrum for fully subtractive and Brun cocycles -/

section Applications

/-- **Pisot spectrum for the `d`-dimensional fully subtractive cocycle under an ergodic measure**:
for `2 ≤ d` and any shift-ergodic probability measure `μ` on `ℕ → Fin d`, if some word `w`
containing every letter of `Fin d` satisfies `0 < μ (wordCylinder (w ++ w))`, then
`fullySubtractiveGL d` has Pisot spectrum (`γ_1^μ > 0 > γ_2^μ`). -/
theorem hasPisotSpectrum_fullySubtractive_of_ergodic {d : ℕ} (hd : 2 ≤ d)
    {μ : Measure (ℕ → Fin d)} [IsProbabilityMeasure μ]
    (herg : Ergodic (TauCeti.Probability.shift (Fin d)) μ)
    (w : List (Fin d)) (hw : ∀ k : Fin d, k ∈ w)
    (hμ_pos : 0 < μ (wordCylinder (w ++ w))) :
    HasPisotSpectrum hd (fullySubtractiveGL d) μ := by
  refine hasPisotSpectrum_of_word_contraction hd (fullySubtractiveGL d)
    (fun k i j ↦ by
      rw [coe_fullySubtractiveGL]; exact fullySubtractiveMatrix_nonneg d k i j)
    (isAdapted_fullySubtractiveDomain hd)
    (fun k ↦ by
      rw [coe_fullySubtractiveGL]
      exact projSetNorm_transpose_fullySubtractive_image_le_one hd k)
    herg (isCocycleLogIntegrable_of_finite (fullySubtractiveGL d) μ) (w ++ w) hμ_pos ?_ ?_
  · rw [coe_wordGL_fullySubtractiveGL]
    exact isStrictlyPositive_fullySubtractiveProd_of_forall_mem fun k ↦
      List.mem_append.mpr (Or.inl (hw k))
  · rw [coe_wordGL_fullySubtractiveGL]
    exact projSetNorm_transpose_fullySubtractiveProd_append_lt_one hd hw

/-- **Pisot spectrum for the `d`-dimensional fully subtractive Bernoulli cocycle** (`2 ≤ d`):
for any full-support probability measure `ν` on `Fin d`, the Bernoulli shift measure `ν^ℕ` has
Pisot spectrum (`γ_1^μ > 0 > γ_2^μ`). -/
theorem hasPisotSpectrum_fullySubtractive_bernoulli {d : ℕ} (hd : 2 ≤ d)
    (ν : Measure (Fin d)) [IsProbabilityMeasure ν] (hν : ∀ k : Fin d, 0 < ν {k}) :
    HasPisotSpectrum hd (fullySubtractiveGL d) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let w : List (Fin d) := List.finRange d
  refine hasPisotSpectrum_fullySubtractive_of_ergodic hd
    (Measure.ergodic_shift_infinitePi_const ν) w (fun k ↦ List.mem_finRange k) ?_
  exact infinitePi_wordCylinder_pos fun j ↦ hν _

/-- **Pisot spectrum for the uniform `d`-dimensional fully subtractive Bernoulli cocycle**
(`2 ≤ d`). -/
theorem hasPisotSpectrum_fullySubtractive_uniform {d : ℕ} (hd : 2 ≤ d) :
    HasPisotSpectrum hd (fullySubtractiveGL d)
      (Measure.infinitePi fun _ : ℕ ↦
        (@PMF.uniformFintype (Fin d) _ ⟨⟨0, by omega⟩⟩).toMeasure) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine hasPisotSpectrum_fullySubtractive_bernoulli hd
    (@PMF.uniformFintype (Fin d) _ ⟨⟨0, by omega⟩⟩).toMeasure fun k ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ k (MeasurableSet.singleton k), PMF.uniformFintype_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- **Pisot spectrum for the `3 × 3` Brun cocycle under an ergodic measure (general word `w^7`)**:
for any shift-ergodic probability measure `μ` on `ℕ → Fin 3`, if `w` contains `2` and
`0 < μ (wordCylinder (w ++ w ++ w ++ w ++ w ++ w ++ w))`, then `brunGL` has Pisot spectrum
(`γ_1^μ > 0 > γ_2^μ`). -/
theorem hasPisotSpectrum_brun_of_ergodic {μ : Measure (ℕ → Fin 3)} [IsProbabilityMeasure μ]
    (herg : Ergodic (TauCeti.Probability.shift (Fin 3)) μ)
    (w : List (Fin 3)) (hw : (2 : Fin 3) ∈ w)
    (hμ_pos : 0 < μ (wordCylinder (w ++ w ++ w ++ w ++ w ++ w ++ w))) :
    HasPisotSpectrum (by decide : 2 ≤ 3) brunGL μ := by
  refine hasPisotSpectrum_of_word_contraction (by decide : 2 ≤ 3) brunGL
    (fun i a b ↦ by rw [coe_brunGL]; exact brunMatrix_nonneg i a b)
    isAdapted_brunDomain
    (fun i ↦ by
      rw [coe_brunGL]
      exact projSetNorm_transpose_brun_image_le_one i)
    herg (isCocycleLogIntegrable_of_finite brunGL μ)
    (w ++ w ++ w ++ w ++ w ++ w ++ w) hμ_pos ?_ ?_
  · rw [coe_wordGL_brunGL]
    exact isStrictlyPositive_brunProd_pow_seven_of_mem hw
  · rw [coe_wordGL_brunGL]
    exact projSetNorm_transpose_brunProd_pow_seven_lt_one hw

/-- **Pisot spectrum for the `3 × 3` Brun cocycle via the block `[2, 2, 2, 2, 2]`**:
for any shift-ergodic probability measure `μ` on `ℕ → Fin 3` assigning positive measure to
`wordCylinder [2, 2, 2, 2, 2]`, `brunGL` has Pisot spectrum (`γ_1^μ > 0 > γ_2^μ`). -/
theorem hasPisotSpectrum_brun_of_five_two {μ : Measure (ℕ → Fin 3)} [IsProbabilityMeasure μ]
    (herg : Ergodic (TauCeti.Probability.shift (Fin 3)) μ)
    (hμ_pos : 0 < μ (wordCylinder [2, 2, 2, 2, 2])) :
    HasPisotSpectrum (by decide : 2 ≤ 3) brunGL μ := by
  refine hasPisotSpectrum_of_word_contraction (by decide : 2 ≤ 3) brunGL
    (fun i a b ↦ by rw [coe_brunGL]; exact brunMatrix_nonneg i a b)
    isAdapted_brunDomain
    (fun i ↦ by
      rw [coe_brunGL]
      exact projSetNorm_transpose_brun_image_le_one i)
    herg (isCocycleLogIntegrable_of_finite brunGL μ) [2, 2, 2, 2, 2] hμ_pos ?_ ?_
  · rw [coe_wordGL_brunGL]
    exact isStrictlyPositive_brunProd_five_two
  · rw [coe_wordGL_brunGL]
    exact projSetNorm_transpose_brunProd_five_two_lt_one

/-- **Pisot spectrum for the `3 × 3` Brun Bernoulli cocycle**: for any probability measure `ν` on
`Fin 3` with `0 < ν {2}`, the Bernoulli shift measure `ν^ℕ` has Pisot spectrum
(`γ_1^μ > 0 > γ_2^μ`). -/
theorem hasPisotSpectrum_brun_bernoulli (ν : Measure (Fin 3)) [IsProbabilityMeasure ν]
    (hν2 : 0 < ν {2}) :
    HasPisotSpectrum (by decide : 2 ≤ 3) brunGL (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  refine hasPisotSpectrum_brun_of_five_two (Measure.ergodic_shift_infinitePi_const ν) ?_
  refine infinitePi_wordCylinder_pos fun j ↦ ?_
  have hw : [2, 2, 2, 2, 2][j.1] = (2 : Fin 3) := by fin_cases j <;> rfl
  rwa [hw]

/-- **Pisot spectrum for the uniform `3 × 3` Brun Bernoulli cocycle**. -/
theorem hasPisotSpectrum_brun_uniform :
    HasPisotSpectrum (by decide : 2 ≤ 3) brunGL
      (Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype (Fin 3)).toMeasure) := by
  refine hasPisotSpectrum_brun_bernoulli (PMF.uniformFintype (Fin 3)).toMeasure ?_
  rw [PMF.toMeasure_apply_singleton _ 2 (MeasurableSet.singleton 2), PMF.uniformFintype_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top 3)

end Applications

end Papers.arxiv_1506_03692
