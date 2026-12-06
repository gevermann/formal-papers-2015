module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Wen Deng, Ji-Qing Han, "Ramanujan
   subspace pursuit for signal periodic decomposition", arXiv:1512.08112 (v1),
   https://arxiv.org/abs/1512.08112. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_1512_08112.Defs
public import Papers.arxiv_1512_08112.OrthogonalDecomp
public import Papers.arxiv_1512_08112.Projection
public import Papers.arxiv_1512_08112.Pursuit

/-!
# Maximum-Likelihood Periodic Energy, EPM Recursion, and Fast RSP

This module formalizes Section 5.2 of Shi-Wen Deng and Ji-Qing Han, *Ramanujan subspace pursuit
for signal periodic decomposition* (`arXiv:1512.08112v1`), proved under standard Lean axioms.

## Main declarations

* `mlePeriodicEnergy`, `starProjection_periodicSubspace_mul_eq_periodicExtend_blockMean`,
  `mlePeriodicEnergy_eq_starProjection_periodicSubspace_norm_sq`: maximum-likelihood periodic
  energy estimator and exact identity with $\|\mathrm{Proj}_{\mathcal{P}_q}(\mathbf{x})\|^2$ when
  $q \mid N$.
* `epmExactEnergy`, `epmPeriodicMetric`,
  `epmExactEnergy_eq_starProjection_ramanujanSubspace_norm_sq`,
  `epmPeriodicMetric_eq_periodicityMetric_starProjection`, `epmExactEnergy_neg_when_not_dvd`:
  divisor-recursion EPM estimator for $\|\mathrm{Proj}_{\mathcal{S}_q}(\mathbf{x})\|^2$ and
  $P(\mathbf{x}_q, q)$, exactness when $q \mid N$, and counterexample showing negative EPM energy
  when $q \nmid N$.
* `frspSelectPeriod`, `frspResidual`, `frspPeriod`, `frspComponent`, `frsp_eq_rsp_of_lcm_dvd`,
  `frsp_hasSum_starProjection_iSup_of_lcm_dvd`, `frsp_hasSum_of_mem_iSup_of_lcm_dvd`,
  `frsp_energy_hasSum_of_mem_iSup_of_lcm_dvd`, `frspPeriodComponent`,
  `frspPeriodComponent_mem_ramanujanSubspace`, `sum_frspPeriodComponent_add_frspResidual`:
  Fast Ramanujan Subspace Pursuit (FRSP) iteration, exact step-by-step equivalence with RSP in
  the divisor regime $\forall q \in \{1, \dots, Q\}, q \mid N$, unconditional convergence onto
  $\bigsqcup_{q=1}^Q \mathcal{S}_q$, and period-aggregated component identities.

## Source correspondence (`arXiv:1512.08112v1`, `script_RSP.tex`)

* Algorithm 1, Equations (53)–(54) (`script_RSP.tex:1338-1381`): `mlePeriodicEnergy`,
  `mlePeriodicEnergy_eq_starProjection_periodicSubspace_norm_sq`, `epmExactEnergy`,
  `epmPeriodicMetric`, `epmExactEnergy_eq_starProjection_ramanujanSubspace_norm_sq`,
  `epmPeriodicMetric_eq_periodicityMetric_starProjection`.
* Algorithm 2 (`script_RSP.tex:1398-1421`): `frspSelectPeriod`, `frspResidual`, `frspPeriod`,
  `frspComponent`, `frsp_eq_rsp_of_lcm_dvd`, `frsp_hasSum_starProjection_iSup_of_lcm_dvd`,
  `frsp_hasSum_of_mem_iSup_of_lcm_dvd`, `frspPeriodComponent`,
  `frspPeriodComponent_mem_ramanujanSubspace`, `sum_frspPeriodComponent_add_frspResidual`.

## Formalization notes

* In Algorithm 1, Equations (53)–(54) (`script_RSP.tex:1338-1381`), when $q \nmid N$, the MLE
  periodic energy is an approximate estimator rather than $\|\mathrm{Proj}_{\mathcal{P}_q}
  (\mathbf{x})\|^2$, and divisor subtraction can yield negative values: for $N = 5$, $q = 4$, and
  $\mathbf{x} = (1, -1, 1, -1, 1)$, `epmExactEnergy_neg_when_not_dvd` shows
  $\widehat{E}_4(\mathbf{x}) = -2 / 5 < 0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1512_08112

open scoped InnerProductSpace
open Matrix

/-! ### Maximum-likelihood periodic energy and EPM divisor recursion -/

/-- Algorithm 1, Equation (54) (`script_RSP.tex:1375-1378`): maximum-likelihood estimator of
the `q`-periodic component energy computed from the autocorrelation function at multiples of `q`.
-/
noncomputable def mlePeriodicEnergy {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((q : ℝ) / (N : ℝ)) * (acf x 0 + 2 * ∑ l ∈ Finset.Icc 1 (N / q - 1), acf x (l * q))

/-- Unapplied definition lemma for `mlePeriodicEnergy`. -/
theorem mlePeriodicEnergy_def {N : ℕ} :
    mlePeriodicEnergy (N := N) = fun (q : ℕ) x ↦
      ((q : ℝ) / (N : ℝ)) *
        (acf x 0 + 2 * ∑ l ∈ Finset.Icc 1 (N / q - 1), acf x (l * q)) := by
  rfl

/-- Evaluation formula for `mlePeriodicEnergy`. -/
@[simp]
theorem mlePeriodicEnergy_apply {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    mlePeriodicEnergy q x =
      ((q : ℝ) / (N : ℝ)) *
        (acf x 0 + 2 * ∑ l ∈ Finset.Icc 1 (N / q - 1), acf x (l * q)) := by
  rfl

private def mulBlockEquiv (q M : ℕ) [NeZero q] : Fin M × Fin q ≃ Fin (q * M) where
  toFun := fun ⟨m, r⟩ ↦ ⟨m.1 * q + r.1, block_index_lt m r⟩
  invFun := fun i ↦
    (⟨i.1 / q, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr (by linarith [i.2])⟩,
     ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩)
  left_inv := fun ⟨m, r⟩ ↦ by
    ext
    · simp [mul_comm m.1 q, Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt r.2]
    · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  right_inv := fun i ↦ by
    ext
    simpa [mul_comm] using Nat.div_add_mod i.1 q

/-- Orthogonal projection of `x ∈ ℝ^{qM}` onto `periodicSubspace q (q * M)` equals the `M`-fold
periodic extension of `blockMean q M x`. -/
theorem starProjection_periodicSubspace_mul_eq_periodicExtend_blockMean
    (q M : ℕ) [NeZero q] [NeZero M] (x : EuclideanSpace ℝ (Fin (q * M))) :
    (periodicSubspace q (q * M)).starProjection x =
      periodicExtend q (q * M) (blockMean q M x) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [periodicSubspace_def]
    exact ⟨blockMean q M x, rfl⟩
  · intro w hw
    rw [periodicSubspace_def] at hw
    obtain ⟨u, rfl⟩ := hw
    rw [PiLp.inner_apply, ← (mulBlockEquiv q M).sum_comp]
    simp only [Fintype.sum_prod_type, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hmod : ∀ m : Fin M,
        (⟨(mulBlockEquiv q M (m, r)).1 % q, Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q) = r := by
      intro m
      ext
      simp [mulBlockEquiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
    have hterm : ∀ m : Fin M,
        periodicExtend q (q * M) u (mulBlockEquiv q M (m, r)) *
          (x (mulBlockEquiv q M (m, r)) -
            periodicExtend q (q * M) (blockMean q M x) (mulBlockEquiv q M (m, r))) =
        u r * (x ⟨m.1 * q + r.1, block_index_lt m r⟩ - blockMean q M x r) := by
      intro m
      rw [periodicExtend_apply, periodicExtend_apply, hmod m]
      rfl
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, blockMean_apply, ← mul_assoc, mul_one_div_cancel hM0,
      one_mul, sub_self, mul_zero]

private lemma norm_sq_periodicExtend_mul (q M : ℕ) [NeZero q]
    (v : EuclideanSpace ℝ (Fin q)) :
    ‖periodicExtend q (q * M) v‖ ^ 2 = (M : ℝ) * ∑ r : Fin q, (v r) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← (mulBlockEquiv q M).sum_comp]
  simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ (m : Fin M) (r : Fin q),
      (periodicExtend q (q * M) v (mulBlockEquiv q M (m, r))) ^ 2 = (v r) ^ 2 := by
    intro m r
    rw [periodicExtend_apply]
    congr 1
    refine congrArg (v ·) (Fin.ext ?_)
    simp [mulBlockEquiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sub_mul_add_lt {q M l : ℕ} (r : Fin q) :
    (M - l) * q + r.1 < q * (M + 1) := by
  have h1 : (M - l) * q ≤ M * q := Nat.mul_le_mul_right q (Nat.sub_le M l)
  have h2 : q * (M + 1) = M * q + q := by ring
  linarith [r.2]

private lemma sum_block_sum_sq_eq_acf_sum (q : ℕ) :
    ∀ M : ℕ, 1 ≤ M → ∀ x : EuclideanSpace ℝ (Fin (q * M)),
      ∑ r : Fin q, (∑ m : Fin M, x ⟨m.1 * q + r.1, block_index_lt m r⟩) ^ 2 =
        acf x 0 + 2 * ∑ l ∈ Finset.Icc 1 (M - 1), acf x (l * q) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro x
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      mul_zero, add_zero, acf_zero, EuclideanSpace.norm_sq_eq]
    have hsum1 : ∀ r : Fin q,
        (∑ m : Fin 1, x ⟨m.1 * q + r.1, block_index_lt m r⟩) ^ 2 =
          (x ⟨r.1, by linarith [r.2]⟩) ^ 2 := by
      intro r
      rw [Fin.sum_univ_one]
      simp
    simp_rw [hsum1, Real.norm_eq_abs, sq_abs]
    refine Fintype.sum_bijective (fun r : Fin q ↦ (⟨r.1, by linarith [r.2]⟩ : Fin (q * 1)))
      ⟨fun a b hab ↦ Fin.ext (Fin.mk.inj hab),
       fun i ↦ ⟨⟨i.1, by linarith [i.2]⟩, rfl⟩⟩ _ _ fun _ ↦ rfl
  | succ M hM ih =>
    intro x
    let xPref : EuclideanSpace ℝ (Fin (q * M)) :=
      WithLp.toLp 2 fun i : Fin (q * M) ↦ x ⟨i.1, by linarith [i.2]⟩
    have hlhs :
        ∑ r : Fin q, (∑ m : Fin (M + 1), x ⟨m.1 * q + r.1, block_index_lt m r⟩) ^ 2 =
          (∑ r : Fin q, (∑ m : Fin M, xPref ⟨m.1 * q + r.1, block_index_lt m r⟩) ^ 2) +
            (∑ r : Fin q, (x ⟨M * q + r.1, by linarith [r.2]⟩) ^ 2) +
            2 * ∑ m : Fin M, ∑ r : Fin q,
              x ⟨m.1 * q + r.1, by linarith [m.2, r.2, block_index_lt m r]⟩ *
                x ⟨M * q + r.1, by linarith [r.2]⟩ := by
      have hexp : ∀ r : Fin q,
          (∑ m : Fin (M + 1), x ⟨m.1 * q + r.1, block_index_lt m r⟩) ^ 2 =
            (∑ m : Fin M, xPref ⟨m.1 * q + r.1, block_index_lt m r⟩) ^ 2 +
              (x ⟨M * q + r.1, by linarith [r.2]⟩) ^ 2 +
              2 * ∑ m : Fin M,
                x ⟨m.1 * q + r.1, by linarith [m.2, r.2, block_index_lt m r]⟩ *
                  x ⟨M * q + r.1, by linarith [r.2]⟩ := by
        intro r
        rw [Fin.sum_univ_castSucc]
        have hpref :
            (∑ m : Fin M,
                x ⟨(Fin.castSucc m).1 * q + r.1, block_index_lt (Fin.castSucc m) r⟩) =
              ∑ m : Fin M, xPref ⟨m.1 * q + r.1, block_index_lt m r⟩ := rfl
        have hlast :
            x ⟨(Fin.last M).1 * q + r.1, block_index_lt (Fin.last M) r⟩ =
              x ⟨M * q + r.1, by linarith [r.2]⟩ := rfl
        rw [hpref, hlast]
        have hmul :
            (∑ m : Fin M, xPref ⟨m.1 * q + r.1, block_index_lt m r⟩) *
                x ⟨M * q + r.1, by linarith [r.2]⟩ =
              ∑ m : Fin M,
                x ⟨m.1 * q + r.1, by linarith [m.2, r.2, block_index_lt m r]⟩ *
                  x ⟨M * q + r.1, by linarith [r.2]⟩ := by
          rw [Finset.sum_mul]
        linarith [add_sq (∑ m : Fin M, xPref ⟨m.1 * q + r.1, block_index_lt m r⟩)
          (x ⟨M * q + r.1, by linarith [r.2]⟩), hmul]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (r : Fin q) (m : Fin M) ↦
          x ⟨m.1 * q + r.1, by linarith [m.2, r.2, block_index_lt m r]⟩ *
            x ⟨M * q + r.1, by linarith [r.2]⟩)]
    have hacf0 :
        acf x 0 = acf xPref 0 + ∑ r : Fin q, (x ⟨M * q + r.1, by linarith [r.2]⟩) ^ 2 := by
      rw [acf_apply, acf_apply]
      simp only [Nat.sub_zero, add_zero]
      have hlen0 : q * (M + 1) = q * M + q := by ring
      have hrng : Finset.range (q * (M + 1)) = Finset.range (q * M + q) :=
        congrArg Finset.range hlen0
      rw [hrng, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : j < q * M := Finset.mem_range.mp hj
        have hj2 : j < q * (M + 1) := by linarith
        simp [hj1, hj2, xPref]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr1 : q * M + r.1 < q * (M + 1) := by linarith [r.2]
        simp only [hr1, ↓reduceDIte, sq]
        congr 1 <;>
          · refine congrArg (x ·) (Fin.ext ?_)
            ring
    have hacf_step : ∀ l ∈ Finset.Icc 1 M,
        acf x (l * q) =
          (if l ≤ M - 1 then acf xPref (l * q) else 0) +
            ∑ r : Fin q,
              x ⟨(M - l) * q + r.1, sub_mul_add_lt r⟩ *
                x ⟨M * q + r.1, by linarith [r.2]⟩ := by
      intro l hl
      obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.mp hl
      by_cases hlt : l ≤ M - 1
      · simp only [hlt, ↓reduceIte]
        rw [acf_apply, acf_apply]
        have hlq_le : l * q ≤ q * M := by
          rw [mul_comm q M]
          exact Nat.mul_le_mul_right q (by omega)
        have hlen : q * (M + 1) - l * q = (q * M - l * q) + q := by
          have : q * (M + 1) = q * M + q := by ring
          omega
        have hrng : Finset.range (q * (M + 1) - l * q) =
            Finset.range ((q * M - l * q) + q) := congrArg Finset.range hlen
        rw [hrng, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < q * M - l * q := Finset.mem_range.mp hj
          have hj1 : j < q * M := by omega
          have hj2 : j + l * q < q * M := by omega
          have hj3 : j < q * (M + 1) := by linarith
          have hj4 : j + l * q < q * (M + 1) := by linarith
          simp [hj1, hj2, hj3, hj4, xPref]
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hqm : q * M = M * q := mul_comm q M
          have hsub_eq : q * M - l * q + r.1 = (M - l) * q + r.1 := by
            rw [hqm, ← Nat.sub_mul]
          have hadd_eq : q * M - l * q + r.1 + l * q = M * q + r.1 := by
            omega
          have hb1 : q * M - l * q + r.1 < q * (M + 1) := by
            have : q * (M + 1) = q * M + q := by ring
            have := r.2
            omega
          have hb2 : q * M - l * q + r.1 + l * q < q * (M + 1) := by
            have : q * (M + 1) = M * q + q := by ring
            have := r.2
            omega
          simp only [hb1, hb2, ↓reduceDIte]
          congr 1 <;> exact congrArg (x ·) (Fin.ext (by assumption))
      · have hl_eq : l = M := by omega
        have hnot : ¬ (l ≤ M - 1) := hlt
        simp only [hnot, ↓reduceIte, zero_add]
        rw [acf_apply]
        have hlen : q * (M + 1) - l * q = q := by
          rw [hl_eq]
          have : q * (M + 1) = M * q + q := by ring
          omega
        have hrng : Finset.range (q * (M + 1) - l * q) = Finset.range q :=
          congrArg Finset.range hlen
        rw [hrng, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hb1 : r.1 < q * (M + 1) := by
          have : q * (M + 1) = M * q + q := by ring
          have := r.2
          omega
        have hb2 : r.1 + l * q < q * (M + 1) := by
          rw [hl_eq]
          have : q * (M + 1) = M * q + q := by ring
          have := r.2
          omega
        simp only [hb1, hb2, ↓reduceDIte]
        congr 1
        · refine congrArg (x ·) (Fin.ext ?_)
          dsimp
          simp [hl_eq]
        · refine congrArg (x ·) (Fin.ext ?_)
          dsimp
          rw [hl_eq, add_comm]
    have hIcc_sum :
        ∑ l ∈ Finset.Icc 1 M, acf x (l * q) =
          (∑ l ∈ Finset.Icc 1 (M - 1), acf xPref (l * q)) +
            ∑ m : Fin M, ∑ r : Fin q,
              x ⟨m.1 * q + r.1, by linarith [m.2, r.2, block_index_lt m r]⟩ *
                x ⟨M * q + r.1, by linarith [r.2]⟩ := by
      rw [Finset.sum_congr rfl hacf_step, Finset.sum_add_distrib]
      congr 1
      · have hsplit : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotMem : M ∉ Finset.Icc 1 (M - 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert hnotMem]
        have hM_not : ¬ (M ≤ M - 1) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hM_not, zero_add]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hl).2 h
      · refine Finset.sum_bij (fun l hl ↦ (⟨M - l, by
            have := (Finset.mem_Icc.mp hl).1; omega⟩ : Fin M))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hab ↦ by
            have ha' := Finset.mem_Icc.mp ha
            have hb' := Finset.mem_Icc.mp hb
            have hval := Fin.mk.inj hab
            omega)
          (fun m _ ↦ ⟨M - m.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          fun l hl ↦ rfl
    rw [hlhs, ih xPref, Nat.add_sub_cancel, hacf0, hIcc_sum]
    ring

/-- **MLE Periodic Energy Identity** (Equation (54), `script_RSP.tex:1375-1378`): when `1 ≤ N`
and `q ∣ N`, `mlePeriodicEnergy q x` equals the squared norm of the orthogonal projection of `x`
onto `periodicSubspace q N`. -/
theorem mlePeriodicEnergy_eq_starProjection_periodicSubspace_norm_sq {q N : ℕ} [NeZero q]
    (hN : 1 ≤ N) (hdvd : q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    mlePeriodicEnergy q x = ‖(periodicSubspace q N).starProjection x‖ ^ 2 := by
  obtain ⟨M, rfl⟩ := hdvd
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0
    omega
  have : NeZero M := ⟨by omega⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdiv : q * M / q = M := Nat.mul_div_right M (NeZero.pos q)
  rw [starProjection_periodicSubspace_mul_eq_periodicExtend_blockMean,
    norm_sq_periodicExtend_mul, mlePeriodicEnergy_apply, hdiv]
  have hmean_sq :
      (M : ℝ) * (∑ r : Fin q, (blockMean q M x r) ^ 2) =
        (1 / (M : ℝ)) *
          ∑ r : Fin q, (∑ m : Fin M, x ⟨m.1 * q + r.1, block_index_lt m r⟩) ^ 2 := by
    simp_rw [blockMean_apply, mul_pow, ← Finset.mul_sum]
    field_simp [hM0]
  rw [hmean_sq, sum_block_sum_sq_eq_acf_sum q M hM1 x]
  congr 1
  push_cast
  field_simp [hq0, hM0]

/-- Algorithm 1, Equation (53) (`script_RSP.tex:1338-1369`): divisor-recursion EPM estimator for
the squared norm of the orthogonal projection of `x` onto `ramanujanSubspace q N`. -/
noncomputable def epmExactEnergy {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (q : ℕ) : ℝ :=
  mlePeriodicEnergy q x - ∑ d ∈ q.properDivisors.attach, epmExactEnergy x d.1
termination_by q
decreasing_by
  exact (Nat.mem_properDivisors.mp d.2).2

/-- Recurrence formula for `epmExactEnergy` over `q.properDivisors`. -/
theorem epmExactEnergy_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (q : ℕ) :
    epmExactEnergy x q =
      mlePeriodicEnergy q x - ∑ d ∈ q.properDivisors, epmExactEnergy x d := by
  rw [epmExactEnergy, Finset.sum_attach]

/-- Initial condition `epmExactEnergy x 1 = mlePeriodicEnergy 1 x`. -/
@[simp]
theorem epmExactEnergy_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    epmExactEnergy x 1 = mlePeriodicEnergy 1 x := by
  rw [epmExactEnergy_apply, Nat.properDivisors_one, Finset.sum_empty, sub_zero]

/-- EPM periodicity-metric estimator `((N + q) / (2 * q)) * epmExactEnergy x q`. -/
noncomputable def epmPeriodicMetric {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((N + q : ℝ) / (2 * (q : ℝ))) * epmExactEnergy x q

/-- Unapplied definition lemma for `epmPeriodicMetric`. -/
theorem epmPeriodicMetric_def {N : ℕ} :
    epmPeriodicMetric (N := N) = fun (q : ℕ) x ↦
      ((N + q : ℝ) / (2 * (q : ℝ))) * epmExactEnergy x q := by
  rfl

/-- Evaluation formula for `epmPeriodicMetric`. -/
@[simp]
theorem epmPeriodicMetric_apply {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    epmPeriodicMetric q x = ((N + q : ℝ) / (2 * (q : ℝ))) * epmExactEnergy x q := by
  rfl

/-- **EPM Exactness Theorem (Energy)** (Algorithm 1, Equation (53), `script_RSP.tex:1338-1369`):
when `1 ≤ N` and `q ∣ N` (`q ≥ 1`), `epmExactEnergy x q` equals
`‖(ramanujanSubspace q N).starProjection x‖ ^ 2`. -/
theorem epmExactEnergy_eq_starProjection_ramanujanSubspace_norm_sq {q N : ℕ} [NeZero q]
    (hN : 1 ≤ N) (hdvd : q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    epmExactEnergy x q = ‖(ramanujanSubspace q N).starProjection x‖ ^ 2 := by
  have hstrong : ∀ m : ℕ, 1 ≤ m → m ∣ N →
      ∀ [NeZero m], epmExactEnergy x m = ‖(ramanujanSubspace m N).starProjection x‖ ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hkN _
      rw [epmExactEnergy_apply,
        mlePeriodicEnergy_eq_starProjection_periodicSubspace_norm_sq hN hkN x]
      have hpyth := periodicSubspace_norm_sq_eq_sum_starProjection hkN
        (Submodule.starProjection_apply_mem (periodicSubspace k N) x)
      have hcomp : ∀ d : k.divisors,
          (ramanujanSubspace d.1 N).starProjection ((periodicSubspace k N).starProjection x) =
            (ramanujanSubspace d.1 N).starProjection x := by
        intro d
        have hle : ramanujanSubspace d.1 N ≤ periodicSubspace k N :=
          ramanujanSubspace_le_periodicSubspace_of_dvd (Nat.dvd_of_mem_divisors d.2)
        exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) x
      simp_rw [hcomp] at hpyth
      let f : ℕ → ℝ := fun d ↦
        if hd : d = 0 then 0
        else ‖(@ramanujanSubspace d N ⟨hd⟩).starProjection x‖ ^ 2
      have hf_eq : ∀ (d : ℕ) [NeZero d],
          f d = ‖(ramanujanSubspace d N).starProjection x‖ ^ 2 := by
        intro d _
        simp [f, NeZero.ne d]
      have hdiv_sum :
          (∑ d : k.divisors, ‖(ramanujanSubspace d.1 N).starProjection x‖ ^ 2) =
            ∑ d ∈ k.divisors, f d := by
        rw [← Finset.sum_coe_sort k.divisors f]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        exact (hf_eq d.1).symm
      rw [hpyth, hdiv_sum, ← Nat.insert_self_properDivisors (NeZero.ne k),
        Finset.sum_insert Nat.self_notMem_properDivisors, hf_eq k]
      have hprop_sum :
          ∑ d ∈ k.properDivisors, epmExactEnergy x d = ∑ d ∈ k.properDivisors, f d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_properDivisors hd
        obtain ⟨hdk, hd_lt⟩ := Nat.mem_properDivisors.mp hd
        have : NeZero d := ⟨by omega⟩
        rw [ih d hd_lt hd_pos (hdk.trans hkN), hf_eq d]
      rw [hprop_sum]
      ring
  exact hstrong q (NeZero.pos q) hdvd

/-- **EPM Exactness Theorem (Periodicity Metric)**: when `1 ≤ N` and `q ∣ N` (`q ≥ 1`),
`epmPeriodicMetric q x` equals the exact periodicity metric
`periodicityMetric q ((ramanujanSubspace q N).starProjection x)`. -/
theorem epmPeriodicMetric_eq_periodicityMetric_starProjection {q N : ℕ} [NeZero q]
    (hN : 1 ≤ N) (hdvd : q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    epmPeriodicMetric q x =
      periodicityMetric q ((ramanujanSubspace q N).starProjection x) := by
  rw [epmPeriodicMetric_apply,
    epmExactEnergy_eq_starProjection_ramanujanSubspace_norm_sq hN hdvd x,
    periodicityMetric_starProjection_eq_of_dvd hdvd x]

/-- Concrete counterexample at `N = 5`, `q = 4` (`4 ∤ 5`) showing that for
`x = (1, -1, 1, -1, 1)`, `epmExactEnergy x 4 = -2 / 5 < 0`, so `epmExactEnergy` can take
negative values and differs from `‖(ramanujanSubspace 4 5).starProjection x‖ ^ 2 ≥ 0` when
`q ∤ N`. -/
theorem epmExactEnergy_neg_when_not_dvd :
    let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, -1, 1, -1, 1]
    ¬ (4 ∣ 5) ∧
      epmExactEnergy x 4 = -2 / 5 ∧
      epmExactEnergy x 4 < 0 ∧
      epmExactEnergy x 4 ≠ ‖(ramanujanSubspace 4 5).starProjection x‖ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, -1, 1, -1, 1]
  have h0 : acf x 0 = 5 := by
    rw [acf_eq_sum_fin]
    simp [Fin.sum_univ_succ, x]
    norm_num
  have h1 : acf x 1 = -4 := by
    rw [acf_eq_sum_fin]
    simp [Fin.sum_univ_succ, x]
    norm_num
  have h2 : acf x 2 = 3 := by
    rw [acf_eq_sum_fin]
    simp [Fin.sum_univ_succ, x]
    norm_num
  have h3 : acf x 3 = -2 := by
    rw [acf_eq_sum_fin]
    simp [Fin.sum_univ_succ, x]
    norm_num
  have h4 : acf x 4 = 1 := by
    rw [acf_eq_sum_fin]
    simp [x]
  have hmle1 : mlePeriodicEnergy 1 x = 1 / 5 := by
    rw [mlePeriodicEnergy_apply, h0]
    have hIcc1 : Finset.Icc 1 (5 / 1 - 1) = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hIcc1]
    simp [h1, h2, h3, h4]
    norm_num
  have hmle2 : mlePeriodicEnergy 2 x = 22 / 5 := by
    rw [mlePeriodicEnergy_apply, h0]
    have hIcc2 : Finset.Icc 1 (5 / 2 - 1) = ({1} : Finset ℕ) := by decide
    rw [hIcc2]
    simp [h2]
    norm_num
  have hmle4 : mlePeriodicEnergy 4 x = 4 := by
    rw [mlePeriodicEnergy_apply, h0]
    have hIcc4 : Finset.Icc 1 (5 / 4 - 1) = (∅ : Finset ℕ) := by decide
    rw [hIcc4]
    norm_num
  have hepm1 : epmExactEnergy x 1 = 1 / 5 := by
    rw [epmExactEnergy_one, hmle1]
  have hepm2 : epmExactEnergy x 2 = 21 / 5 := by
    have hdiv2 : (2 : ℕ).properDivisors = {1} := by decide
    rw [epmExactEnergy_apply, hdiv2, Finset.sum_singleton, hmle2, hepm1]
    norm_num
  have hepm4 : epmExactEnergy x 4 = -2 / 5 := by
    have hdiv4 : (4 : ℕ).properDivisors = {1, 2} := by decide
    rw [epmExactEnergy_apply, hdiv4, Finset.sum_pair (by decide), hmle4, hepm1, hepm2]
    norm_num
  have hnonneg : 0 ≤ ‖(ramanujanSubspace 4 5).starProjection x‖ ^ 2 := sq_nonneg _
  exact ⟨by decide, hepm4, by linarith, by linarith⟩

/-! ### Fast Ramanujan Subspace Pursuit (FRSP) and equivalence with RSP -/

/-- Canonical deterministic FRSP period selector choosing `q ∈ Finset.Icc 1 Q` maximizing
`epmPeriodicMetric q r`. -/
noncomputable def frspSelectPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) : ℕ :=
  selectMaxPeriod Q fun q ↦ epmPeriodicMetric q.1 r

/-- Unapplied definition lemma for `frspSelectPeriod`. -/
theorem frspSelectPeriod_def {N : ℕ} (Q : ℕ) [NeZero Q] :
    frspSelectPeriod (N := N) Q = fun r ↦
      selectMaxPeriod Q fun q ↦ epmPeriodicMetric q.1 r := by
  rfl

/-- Evaluation of `frspSelectPeriod` via `selectMaxPeriod`. -/
theorem frspSelectPeriod_eq_selectMaxPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) :
    frspSelectPeriod Q r = selectMaxPeriod Q (fun q ↦ epmPeriodicMetric q.1 r) := by
  rfl

/-- Every period returned by `frspSelectPeriod Q r` belongs to `Finset.Icc 1 Q`. -/
theorem frspSelectPeriod_mem {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) :
    frspSelectPeriod Q r ∈ Finset.Icc 1 Q :=
  selectMaxPeriod_mem Q _

/-- Scoped `NeZero` instance for `frspSelectPeriod Q r`. -/
scoped instance instNeZeroFrspSelectPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) : NeZero (frspSelectPeriod Q r) :=
  ⟨Nat.ne_of_gt (Finset.mem_Icc.mp (frspSelectPeriod_mem Q r)).1⟩

/-- Optimality of `frspSelectPeriod`: every candidate period `q ∈ Finset.Icc 1 Q` has EPM
periodicity metric at most that of `frspSelectPeriod Q r`. -/
theorem epmPeriodicMetric_le_frspSelectPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
    epmPeriodicMetric q r ≤ epmPeriodicMetric (frspSelectPeriod Q r) r :=
  le_selectMaxPeriod Q (fun p : Finset.Icc 1 Q ↦ epmPeriodicMetric p.1 r) ⟨q, hq⟩

/-- Residual signal sequence generated by Fast Ramanujan Subspace Pursuit with maximum period `Q`
starting from `x`. -/
noncomputable def frspResidual {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x
  | k + 1 =>
    let r := frspResidual Q x k
    let q := frspSelectPeriod Q r
    r - (ramanujanSubspace q N).starProjection r

/-- Dominant period selected at step `k` of Fast Ramanujan Subspace Pursuit. -/
noncomputable def frspPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : ℕ :=
  frspSelectPeriod Q (frspResidual Q x k)

/-- Scoped `NeZero` instance for `frspPeriod Q x k`. -/
scoped instance instNeZeroFrspPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : NeZero (frspPeriod Q x k) :=
  instNeZeroFrspSelectPeriod Q (frspResidual Q x k)

/-- Periodic component extracted at step `k` of Fast Ramanujan Subspace Pursuit. -/
noncomputable def frspComponent {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (ramanujanSubspace (frspPeriod Q x k) N).starProjection (frspResidual Q x k)

/-- Initial residual identity `frspResidual Q x 0 = x`. -/
@[simp]
theorem frspResidual_zero {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) :
    frspResidual Q x 0 = x := by
  rfl

/-- Unapplied definition lemma for `frspPeriod`. -/
theorem frspPeriod_def {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) :
    frspPeriod Q x = fun k ↦ frspSelectPeriod Q (frspResidual Q x k) := by
  rfl

/-- Evaluation formula for `frspPeriod`. -/
theorem frspPeriod_apply {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    frspPeriod Q x k = frspSelectPeriod Q (frspResidual Q x k) := by
  rfl

/-- Every selected FRSP period belongs to `Finset.Icc 1 Q`. -/
theorem frspPeriod_mem {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    frspPeriod Q x k ∈ Finset.Icc 1 Q :=
  frspSelectPeriod_mem Q (frspResidual Q x k)

/-- Unapplied definition lemma for `frspComponent`. -/
theorem frspComponent_def {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) :
    frspComponent Q x = fun k ↦
      (ramanujanSubspace (frspPeriod Q x k) N).starProjection (frspResidual Q x k) := by
  rfl

/-- Evaluation formula for `frspComponent`. -/
theorem frspComponent_apply {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    frspComponent Q x k =
      (ramanujanSubspace (frspPeriod Q x k) N).starProjection (frspResidual Q x k) := by
  rfl

/-- Every extracted FRSP component belongs to its selected Ramanujan subspace. -/
theorem frspComponent_mem {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    frspComponent Q x k ∈ ramanujanSubspace (frspPeriod Q x k) N := by
  rw [frspComponent_apply]
  exact Submodule.starProjection_apply_mem _ _

/-- Step recurrence `frspResidual Q x (k + 1) = frspResidual Q x k - frspComponent Q x k`. -/
@[simp]
theorem frspResidual_succ {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    frspResidual Q x (k + 1) = frspResidual Q x k - frspComponent Q x k := by
  rfl

/-- Finite telescoping signal decomposition for FRSP after `K` iterations. -/
theorem frsp_partial_sum {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (K : ℕ) :
    x = (∑ k ∈ Finset.range K, frspComponent Q x k) + frspResidual Q x K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, frspResidual_succ]
    conv_lhs => rw [ih]
    abel

/-- Whenever `1 ≤ N` and every candidate period `q ∈ Finset.Icc 1 Q` divides `N`,
`frspSelectPeriod` coincides with `rspSelectPeriod`. -/
theorem frspSelectPeriod_eq_rspSelectPeriod_of_lcm_dvd {N Q : ℕ} [NeZero Q]
    (hN : 1 ≤ N) (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N)
    (r : EuclideanSpace ℝ (Fin N)) :
    frspSelectPeriod Q r = rspSelectPeriod Q r := by
  rw [frspSelectPeriod_eq_selectMaxPeriod, rspSelectPeriod_eq_selectMaxPeriod]
  exact selectMaxPeriod_congr Q fun q ↦
    epmPeriodicMetric_eq_periodicityMetric_starProjection hN (hdvd q.1 q.2) r

private lemma ramanujanSubspace_congr {a b N : ℕ} [NeZero a] [NeZero b]
    (hab : a = b) :
    ramanujanSubspace a N = ramanujanSubspace b N := by
  subst hab
  rfl

private lemma starProjection_ramanujanSubspace_congr {a b N : ℕ} [NeZero a] [NeZero b]
    (hab : a = b) (r : EuclideanSpace ℝ (Fin N)) :
    (ramanujanSubspace a N).starProjection r = (ramanujanSubspace b N).starProjection r := by
  subst hab
  rfl

/-- **FRSP–RSP Equivalence Theorem** (Algorithm 2, `script_RSP.tex:1398-1421`): whenever `1 ≤ N`
and every candidate period `q ∈ Finset.Icc 1 Q` divides `N`, Fast Ramanujan Subspace Pursuit
produces the exact same selected periods, periodic components, and residuals as Ramanujan Subspace
Pursuit at every iteration `k`. -/
theorem frsp_eq_rsp_of_lcm_dvd {N Q : ℕ} [NeZero Q] (hN : 1 ≤ N)
    (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    frspPeriod Q x k = rspPeriod Q x k ∧
      frspComponent Q x k = rspComponent Q x k ∧
      frspResidual Q x k = rspResidual Q x k := by
  have hres : ∀ m : ℕ, frspResidual Q x m = rspResidual Q x m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : frspPeriod Q x m = rspPeriod Q x m := by
        rw [frspPeriod_apply, rspPeriod_apply, ih,
          frspSelectPeriod_eq_rspSelectPeriod_of_lcm_dvd hN hdvd]
      have hc : frspComponent Q x m = rspComponent Q x m := by
        rw [frspComponent_apply, rspComponent_apply, ih]
        exact starProjection_ramanujanSubspace_congr hp (rspResidual Q x m)
      rw [frspResidual_succ, rspResidual_succ, ih, hc]
  have hp : frspPeriod Q x k = rspPeriod Q x k := by
    rw [frspPeriod_apply, rspPeriod_apply, hres k,
      frspSelectPeriod_eq_rspSelectPeriod_of_lcm_dvd hN hdvd]
  have hc : frspComponent Q x k = rspComponent Q x k := by
    rw [frspComponent_apply, rspComponent_apply, hres k]
    exact starProjection_ramanujanSubspace_congr hp (rspResidual Q x k)
  exact ⟨hp, hc, hres k⟩

private lemma starProjection_ramanujanSubspace_iSup_Icc_of_dvd {N Q : ℕ}
    (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    (⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N).starProjection x =
      ∑ q : Finset.Icc 1 Q, (ramanujanSubspace q.1 N).starProjection x := by
  have horth : OrthogonalFamily ℝ (fun q : Finset.Icc 1 Q ↦ ramanujanSubspace q.1 N)
      (fun q ↦ (ramanujanSubspace q.1 N).subtypeₗᵢ) := by
    rw [orthogonalFamily_iff_pairwise]
    intro q₁ q₂ hne
    exact isOrtho_ramanujanSubspace_of_dvd_ne (dvd_refl N) (hdvd q₁.1 q₁.2) (hdvd q₂.1 q₂.2)
      (Subtype.coe_ne_coe.mpr hne)
  refine (horth.sum_projection_of_mem_iSup
      ((⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N).starProjection x)
      (Submodule.starProjection_apply_mem _ x)).symm.trans ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact DFunLike.congr_fun
    (Submodule.starProjection_comp_starProjection_of_le
      (le_iSup (fun q' : Finset.Icc 1 Q ↦ ramanujanSubspace q'.1 N) q)) x

private lemma rsp_isOrtho_step_of_dvd {N Q : ℕ} [NeZero Q]
    (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    ∀ k : ℕ,
      (∀ q : Finset.Icc 1 Q, ∀ j < k, q.1 = rspPeriod Q x j →
        (ramanujanSubspace q.1 N).starProjection (rspResidual Q x k) = 0) ∧
      (∀ q : Finset.Icc 1 Q, (∀ j < k, rspPeriod Q x j ≠ q.1) →
        (ramanujanSubspace q.1 N).starProjection (rspResidual Q x k) =
          (ramanujanSubspace q.1 N).starProjection x) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun q j hj _ ↦ absurd hj (Nat.not_lt_zero j),
      fun q _ ↦ by rw [rspResidual_zero]⟩
  | succ k ih =>
    have hsucc_proj : ∀ q : Finset.Icc 1 Q,
        (ramanujanSubspace q.1 N).starProjection (rspResidual Q x (k + 1)) =
          (ramanujanSubspace q.1 N).starProjection (rspResidual Q x k) -
            (if q.1 = rspPeriod Q x k then rspComponent Q x k else 0) := by
      intro q
      rw [rspResidual_succ, map_sub]
      congr 1
      by_cases hq : q.1 = rspPeriod Q x k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h), rspComponent_apply,
          ramanujanSubspace_congr hq]
        exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq), rspComponent_apply]
        have horth := isOrtho_ramanujanSubspace_of_dvd_ne (dvd_refl N)
          (hdvd q.1 q.2) (hdvd (rspPeriod Q x k) (rspPeriod_mem Q x k)) hq
        exact DFunLike.congr_fun
          (Submodule.starProjection_comp_starProjection_eq_zero_iff.mpr horth)
          (rspResidual Q x k)
    refine ⟨fun q j hj hqj ↦ ?_, fun q hne ↦ ?_⟩
    · rw [hsucc_proj q]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · rw [ih.1 q j hj_lt hqj, zero_sub]
        by_cases hqk : q.1 = rspPeriod Q x k
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqk h), rspComponent_apply,
            ← starProjection_ramanujanSubspace_congr hqk, ih.1 q j hj_lt hqj, neg_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqk), neg_zero]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqj h), rspComponent_apply,
          ← starProjection_ramanujanSubspace_congr hqj, sub_self]
    · rw [hsucc_proj q,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hne k (Nat.lt_succ_self k))),
        sub_zero]
      exact ih.2 q fun j hj ↦ hne j (Nat.lt_trans hj (Nat.lt_succ_self k))

private lemma rsp_period_inj_of_residual_ne {N Q : ℕ} [NeZero Q]
    (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N))
    {k : ℕ} (hk : rspComponent Q x k ≠ 0) :
    ∀ j < k, rspPeriod Q x j ≠ rspPeriod Q x k := by
  intro j hj heq
  have hzero := (rsp_isOrtho_step_of_dvd hdvd x k).1
    ⟨rspPeriod Q x k, rspPeriod_mem Q x k⟩ j hj heq.symm
  exact hk (by simpa [rspComponent_apply] using hzero)

private lemma rsp_component_eq_zero_of_ge {N Q : ℕ} [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) {b m : ℕ} (hbm : b ≤ m) (hb : rspComponent Q x b = 0) :
    rspComponent Q x m = 0 := by
  induction m, hbm using Nat.le_induction with
  | base => exact hb
  | succ m hm ih =>
    have hres_eq : rspResidual Q x (m + 1) = rspResidual Q x m := by
      rw [rspResidual_succ, ih, sub_zero]
    have hp_eq : rspPeriod Q x (m + 1) = rspPeriod Q x m := by
      rw [rspPeriod_apply, rspPeriod_apply, hres_eq]
    rw [rspComponent_apply, hres_eq, starProjection_ramanujanSubspace_congr hp_eq]
    simpa [rspComponent_apply] using ih

private lemma rsp_component_eq_zero_of_ge_of_dvd {N Q : ℕ} [NeZero Q]
    (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    ∀ k : ℕ, Q ≤ k → rspComponent Q x k = 0 := by
  intro k hk
  by_contra hne
  have hmem : ∀ j ∈ Finset.range (k + 1), rspPeriod Q x j ∈ Finset.Icc 1 Q :=
    fun j _ ↦ rspPeriod_mem Q x j
  have hinj : ∀ a ∈ Finset.range (k + 1), ∀ b ∈ Finset.range (k + 1),
      rspPeriod Q x a = rspPeriod Q x b → a = b := by
    intro a ha b hb hab
    have ha_lt : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb_lt : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hcomp_b : rspComponent Q x b ≠ 0 :=
        fun hb0 ↦ hne (rsp_component_eq_zero_of_ge x hb_lt hb0)
      exact absurd hab (rsp_period_inj_of_residual_ne hdvd x hcomp_b a hlt)
    · rfl
    · have hcomp_a : rspComponent Q x a ≠ 0 :=
        fun ha0 ↦ hne (rsp_component_eq_zero_of_ge x ha_lt ha0)
      exact absurd hab.symm (rsp_period_inj_of_residual_ne hdvd x hcomp_a b hgt)
  have hcard : (Finset.range (k + 1)).card ≤ (Finset.Icc 1 Q).card :=
    Finset.card_le_card_of_injOn (rspPeriod Q x) hmem hinj
  simp only [Finset.card_range, Nat.card_Icc] at hcard
  omega

private lemma rsp_residual_sub_proj_iSup_of_dvd {N Q : ℕ} [NeZero Q]
    (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    (⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N).starProjection (rspResidual Q x Q) = 0 := by
  rw [starProjection_ramanujanSubspace_iSup_Icc_of_dvd hdvd]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hhit : ∃ j < Q, rspPeriod Q x j = q.1
  · obtain ⟨j, hj, hqj⟩ := hhit
    exact (rsp_isOrtho_step_of_dvd hdvd x Q).1 q j hj hqj.symm
  · have hcompQ : rspComponent Q x Q = 0 := rsp_component_eq_zero_of_ge_of_dvd hdvd x Q le_rfl
    have hpm_q :
        periodicityMetric q.1 ((ramanujanSubspace q.1 N).starProjection (rspResidual Q x Q)) ≤
          periodicityMetric (rspPeriod Q x Q) (rspComponent Q x Q) := by
      simpa only [rspComponent_apply, rspPeriod_apply] using
        periodicityMetric_le_rspSelectPeriod Q (rspResidual Q x Q) q.1 q.2
    rw [hcompQ, periodicityMetric_zero_signal] at hpm_q
    have hnorm_le : ‖(ramanujanSubspace q.1 N).starProjection (rspResidual Q x Q)‖ ^ 2 ≤ 0 :=
      (norm_sq_le_periodicityMetric_of_mem_ramanujanSubspace
        (Submodule.starProjection_apply_mem _ _)).trans hpm_q
    have hnorm0 : ‖(ramanujanSubspace q.1 N).starProjection (rspResidual Q x Q)‖ = 0 := by
      have : ‖(ramanujanSubspace q.1 N).starProjection (rspResidual Q x Q)‖ ^ 2 = 0 :=
        le_antisymm hnorm_le (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    exact norm_eq_zero.mp hnorm0

/-- In the divisor regime (`∀ q ∈ Finset.Icc 1 Q, q ∣ N`), FRSP terminates in at most `Q` steps:
every `frspComponent Q x k` for `k ≥ Q` vanishes, and the partial sum over the first `Q` steps
equals the orthogonal projection of `x` onto `⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N`. -/
theorem frsp_sum_range_eq_starProjection_iSup_of_lcm_dvd {N Q : ℕ} [NeZero Q]
    (hN : 1 ≤ N) (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    (∑ k ∈ Finset.range Q, frspComponent Q x k) =
      (⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N).starProjection x := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := ⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N
  have hsum_eq :
      ∑ k ∈ Finset.range Q, frspComponent Q x k = ∑ k ∈ Finset.range Q, rspComponent Q x k :=
    Finset.sum_congr rfl fun k _ ↦ (frsp_eq_rsp_of_lcm_dvd hN hdvd x k).2.1
  rw [hsum_eq]
  have hmem_S : (∑ k ∈ Finset.range Q, rspComponent Q x k) ∈ S := by
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    exact Submodule.mem_iSup_of_mem ⟨rspPeriod Q x k, rspPeriod_mem Q x k⟩ (rspComponent_mem Q x k)
  have hpart := rsp_partial_sum Q x Q
  have hproj_part := congrArg (S.starProjection) hpart
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem_S,
    rsp_residual_sub_proj_iSup_of_dvd hdvd x, add_zero] at hproj_part
  exact hproj_part.symm

/-- In the divisor regime (`1 ≤ N` and `∀ q ∈ Finset.Icc 1 Q, q ∣ N`), FRSP components vanish
for all `k ≥ Q` and sum unconditionally to the orthogonal projection of `x` onto
`⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N`. -/
theorem frsp_hasSum_starProjection_iSup_of_lcm_dvd {N Q : ℕ} [NeZero Q]
    (hN : 1 ≤ N) (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    HasSum (fun k ↦ frspComponent Q x k)
      ((⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N).starProjection x) := by
  rw [← frsp_sum_range_eq_starProjection_iSup_of_lcm_dvd hN hdvd x]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range Q) fun k hk ↦ ?_
  have hk_ge : Q ≤ k := by simpa [Finset.mem_range] using hk
  rw [(frsp_eq_rsp_of_lcm_dvd hN hdvd x k).2.1]
  exact rsp_component_eq_zero_of_ge_of_dvd hdvd x k hk_ge

/-- In the divisor regime (`1 ≤ N` and `∀ q ∈ Finset.Icc 1 Q, q ∣ N`), the FRSP components of any
signal `x ∈ ⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N` sum unconditionally (in at most `Q`
nonzero steps) to `x`. -/
theorem frsp_hasSum_of_mem_iSup_of_lcm_dvd {N Q : ℕ} [NeZero Q]
    (hN : 1 ≤ N) (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N) :
    HasSum (fun k ↦ frspComponent Q x k) x := by
  have h := frsp_hasSum_starProjection_iSup_of_lcm_dvd hN hdvd x
  rwa [Submodule.starProjection_eq_self_iff.mpr hx] at h

/-- In the divisor regime (`1 ≤ N` and `∀ q ∈ Finset.Icc 1 Q, q ∣ N`), the squared norms of the
FRSP components sum unconditionally to the squared projection norm onto
`⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N`. -/
theorem frsp_energy_hasSum_starProjection_iSup_of_lcm_dvd {N Q : ℕ} [NeZero Q]
    (hN : 1 ≤ N) (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    HasSum (fun k ↦ ‖frspComponent Q x k‖ ^ 2)
      (‖(⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N).starProjection x‖ ^ 2) := by
  have hcomp_zero : ∀ k ∉ Finset.range Q, ‖frspComponent Q x k‖ ^ 2 = 0 := by
    intro k hk
    have hk_ge : Q ≤ k := by simpa [Finset.mem_range] using hk
    rw [(frsp_eq_rsp_of_lcm_dvd hN hdvd x k).2.1,
      rsp_component_eq_zero_of_ge_of_dvd hdvd x k hk_ge]
    simp
  have hsum_eq :
      ∑ k ∈ Finset.range Q, ‖frspComponent Q x k‖ ^ 2 =
        ‖(⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N).starProjection x‖ ^ 2 := by
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := ⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N
    have hcomp_eq : ∀ k ∈ Finset.range Q, frspComponent Q x k = rspComponent Q x k :=
      fun k _ ↦ (frsp_eq_rsp_of_lcm_dvd hN hdvd x k).2.1
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hcomp_eq k hk]]
    have hpart_norm : ‖x‖ ^ 2 =
        (∑ k ∈ Finset.range Q, ‖rspComponent Q x k‖ ^ 2) + ‖rspResidual Q x Q‖ ^ 2 :=
      rsp_energy_partial_sum Q x Q
    have hmem_sum : (∑ k ∈ Finset.range Q, rspComponent Q x k) ∈ S :=
      Submodule.sum_mem _ fun k _ ↦
        Submodule.mem_iSup_of_mem ⟨rspPeriod Q x k, rspPeriod_mem Q x k⟩ (rspComponent_mem Q x k)
    have horth_res : rspResidual Q x Q ∈ Sᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff]
      exact rsp_residual_sub_proj_iSup_of_dvd hdvd x
    have hinner0 : ⟪∑ k ∈ Finset.range Q, rspComponent Q x k, rspResidual Q x Q⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem_sum horth_res
    have hdecomp := rsp_partial_sum Q x Q
    have hnorm_sum_eq : ‖x‖ ^ 2 =
        ‖∑ k ∈ Finset.range Q, rspComponent Q x k‖ ^ 2 + ‖rspResidual Q x Q‖ ^ 2 := by
      conv_lhs => rw [hdecomp, norm_add_sq_real, hinner0, mul_zero, add_zero]
    have hsum_vec := frsp_sum_range_eq_starProjection_iSup_of_lcm_dvd hN hdvd x
    rw [Finset.sum_congr rfl hcomp_eq] at hsum_vec
    rw [hsum_vec] at hnorm_sum_eq
    linarith [hpart_norm]
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hcomp_zero

/-- In the divisor regime (`1 ≤ N` and `∀ q ∈ Finset.Icc 1 Q, q ∣ N`), the squared norms of the
FRSP components of any `x ∈ ⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N` sum unconditionally
to `‖x‖ ^ 2`. -/
theorem frsp_energy_hasSum_of_mem_iSup_of_lcm_dvd {N Q : ℕ} [NeZero Q]
    (hN : 1 ≤ N) (hdvd : ∀ q ∈ Finset.Icc 1 Q, q ∣ N)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ⨆ q : Finset.Icc 1 Q, ramanujanSubspace q.1 N) :
    HasSum (fun k ↦ ‖frspComponent Q x k‖ ^ 2) (‖x‖ ^ 2) := by
  have h := frsp_energy_hasSum_starProjection_iSup_of_lcm_dvd hN hdvd x
  rwa [Submodule.starProjection_eq_self_iff.mpr hx] at h

/-! ### Period-aggregated FRSP components -/

/-- Aggregate period-`q` signal component accumulated over the first `K` iterations of FRSP. -/
noncomputable def frspPeriodComponent {N : ℕ} (Q K : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (q : ℕ) : EuclideanSpace ℝ (Fin N) :=
  ∑ k ∈ (Finset.range K).filter (fun k ↦ frspPeriod Q x k = q), frspComponent Q x k

/-- Unapplied definition lemma for `frspPeriodComponent`. -/
theorem frspPeriodComponent_def {N : ℕ} (Q K : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) :
    frspPeriodComponent Q K x = fun q ↦
      ∑ k ∈ (Finset.range K).filter (fun k ↦ frspPeriod Q x k = q), frspComponent Q x k := by
  rfl

/-- Evaluation formula for `frspPeriodComponent`. -/
@[simp]
theorem frspPeriodComponent_apply {N : ℕ} (Q K : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (q : ℕ) :
    frspPeriodComponent Q K x q =
      ∑ k ∈ (Finset.range K).filter (fun k ↦ frspPeriod Q x k = q), frspComponent Q x k := by
  rfl

/-- Every aggregated period-`q` FRSP component belongs to `ramanujanSubspace q N`. -/
theorem frspPeriodComponent_mem_ramanujanSubspace {N : ℕ} (Q K : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (q : ℕ) [NeZero q] :
    frspPeriodComponent Q K x q ∈ ramanujanSubspace q N := by
  rw [frspPeriodComponent_apply]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hq : frspPeriod Q x k = q := (Finset.mem_filter.mp hk).2
  simpa only [← ramanujanSubspace_congr hq] using frspComponent_mem Q x k

/-- Summing `frspPeriodComponent Q K x q` over `q ∈ Finset.Icc 1 Q` and adding the residual
`frspResidual Q x K` reconstructs `x`. -/
theorem sum_frspPeriodComponent_add_frspResidual {N : ℕ} (Q K : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) :
    (∑ q ∈ Finset.Icc 1 Q, frspPeriodComponent Q K x q) + frspResidual Q x K = x := by
  have hfiber :
      ∑ q ∈ Finset.Icc 1 Q, frspPeriodComponent Q K x q =
        ∑ k ∈ Finset.range K, frspComponent Q x k := by
    simp only [frspPeriodComponent_apply]
    exact Finset.sum_fiberwise_of_maps_to
      (s := Finset.range K) (t := Finset.Icc 1 Q) (g := frspPeriod Q x)
      (fun k _ ↦ frspPeriod_mem Q x k) (fun k ↦ frspComponent Q x k)
  rw [hfiber, ← frsp_partial_sum Q x K]

end Papers.arxiv_1512_08112
