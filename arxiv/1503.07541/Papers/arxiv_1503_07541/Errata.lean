module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "Stability and
   Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods",
   arXiv:1503.07541v1, https://arxiv.org/abs/1503.07541. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_07541.VectorLyapunov

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.PathConnected

/-!
# Formalization Notes: Counterexamples and Repaired Guarantees

Formal counterexamples on genuine carriers for three compiled-source statement discrepancies in
`ecc_v8.tex` (`arXiv:1503.07541v1`), together with their repaired formal guarantees:

1. **Note 1 (`ecc_v8.tex:428`, Lemma 1 when `lim_k ε_i^k ≠ 0`)**:
   Under every hypothesis of Lemma 1 except `ε_i^k → 0` (here
   `ε_i^k = 1 / 2 + 1 / (16 * 2^k) → 1 / 2 ≠ 0`), the remark that the origin is stable in the
   sense of Lyapunov does not hold (`erratum1_not_lyapunovStable`), whereas
   `setAsympStable_of_vectorLyapunov_tendsto_limit` yields set asymptotic stability toward the
   residual set `limitResidualSet` (`erratum1_repaired_setAsympStable`).
2. **Note 2 (`ecc_v8.tex:217-222`, Theorem 1 openness of `D`, and `ecc_v8.tex:239`, Eq. (4b))**:
   For any `m > 0`, positive definite `p` with `p(0) = 0`, `G(0) = 0`, and `β > 0`, the closed
   semi-algebraic domain `semiAlgebraicDomain G p β` (Eq. (2)) is never open in `ℝ^m`
   (`erratum2_semiAlgebraicDomain_not_open`); and the literal subset condition in Eq. (4b) holds
   tautologically for every `γ : ℝ` (`erratum2_roa_tautology`), whereas forward invariance and
   attraction require `roaSet G V γ ⊆ semiAlgebraicDomain G p β`
   (`asympStableOn_of_polyDAE_lyapunov`, `sos_lyap_sound`).
3. **Note 3 (`ecc_v8.tex:445-452`, Eq. (19) without strict margin `η > 0`)**:
   Feasibility of the zero-margin SOS condition (`erratum3_sos_zero_margin`) on all stage slices
   allows `nbrDotV` to vanish at a nonzero equilibrium `(1, 1) ∈ stageSet ... 0`, yielding a
   constant trajectory not tending to `0` (`erratum3_not_neg_on_slice`) and violating Eq. (17a)
   (`stageSlice_neg_of_sos` repairs this by requiring `0 < η`; indeed no positive-margin SOS
   certificate exists here, `erratum3_no_pos_margin_sos`).
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology

namespace Papers.arxiv_1503_07541

private lemma isSumSq_C {m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial (Fin m) ℝ) :=
  ⟨MvPolynomial.C (Real.sqrt r), by rw [← map_mul, Real.mul_self_sqrt hr]⟩ |> IsSquare.isSumSq

private lemma isSumSq_const_mul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Fin m) ℝ}
    (hp : IsSumSq p) : IsSumSq (C c * p) :=
  (isSumSq_C hc).mul hp

/-! ## 1. Erratum 1: Instability when Stage Thresholds Converge to a Nonzero Limit -/

section Erratum1

/-- Subsystem state dimensions for the two-node destabilizing interaction counterexample. -/
abbrev erratum1MSub : Fin 2 → ℕ := fun _ ↦ 1

/-- Subsystem algebraic constraint counts (pure ODE system, `p_i = 0`). -/
abbrev erratum1PSub : Fin 2 → ℕ := fun _ ↦ 0

/-- Disjoint subsystem coordinate embeddings into `Fin 2`. -/
def erratum1Idx (i : Fin 2) : Fin (erratum1MSub i) ↪ Fin 2 :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Empty full-system algebraic constraint tuple (`q = 0`). -/
noncomputable def erratum1G : Fin 0 → MvPolynomial (Fin 2) ℝ := Fin.elim0

/-- Empty subsystem algebraic constraint tuple (`p_i = 0`). -/
noncomputable def erratum1Gsub (i : Fin 2) :
    Fin (erratum1PSub i) → MvPolynomial (Fin (erratum1MSub i)) ℝ :=
  Fin.elim0

/-- Isolated stable subsystem dynamics `F_i(z_i) = -z_i`. -/
noncomputable def erratum1Fsub (_i : Fin 2) (_ : Fin (erratum1MSub _i)) :
    MvPolynomial (Fin (erratum1MSub _i)) ℝ :=
  -MvPolynomial.X 0

/-- Pairwise interaction `H_{ij}(z_i, z_j) = 2 z_j (1 - 2 z_i^2)^2` for `i ≠ j`. -/
noncomputable def erratum1Hpair (i j : Fin 2) (_ : Fin (erratum1MSub i)) :
    MvPolynomial (Fin (erratum1MSub i) ⊕ Fin (erratum1MSub j)) ℝ :=
  if i = j then 0 else
    2 * MvPolynomial.X (Sum.inr 0) * (1 - 2 * MvPolynomial.X (Sum.inl 0) ^ 2) ^ 2

/-- Full coupled polynomial vector field on `ℝ^2` for the nonzero-limit counterexample. -/
noncomputable def erratum1F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-MvPolynomial.X 0 + 2 * MvPolynomial.X 1 * (1 - 2 * MvPolynomial.X 0 ^ 2) ^ 2,
    -MvPolynomial.X 1 + 2 * MvPolynomial.X 0 * (1 - 2 * MvPolynomial.X 1 ^ 2) ^ 2]

/-- Quadratic subsystem Lyapunov polynomials `V_i(z_i) = z_i^2`. -/
noncomputable def erratum1V : (i : Fin 2) → MvPolynomial (Fin (erratum1MSub i)) ℝ :=
  fun _ ↦ MvPolynomial.X 0 ^ 2

/-- Strictly decreasing stage threshold sequence `ε_i^k = 1 / 2 + 1 / (16 * 2^k) → 1 / 2`. -/
noncomputable def erratum1Eps : Fin 2 → ℕ → ℝ :=
  fun _ k ↦ (1 / 2 : ℝ) + 1 / (16 * (2 : ℝ) ^ k)

private lemma erratum1_mem_nbrSet (i j : Fin 2) : j ∈ nbrSet erratum1Hpair i := by
  let z0 : EuclideanSpace ℝ (Fin 1) := 0
  let z1 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  fin_cases i <;> fin_cases j
  · exact mem_nbrSet_self erratum1Hpair 0
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z0, z1, 0, by simp [erratum1Hpair, z0, z1]⟩)
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z0, z1, 0, by simp [erratum1Hpair, z0, z1]⟩)
  · exact mem_nbrSet_self erratum1Hpair 1

private lemma erratum1_sum_nbr {α : Type*} [AddCommMonoid α] (i : Fin 2)
    (g : (j : Fin 2) → j ∈ nbrSet erratum1Hpair i → α) :
    (∑ j : ↥(nbrSet erratum1Hpair i), g j.1 j.2) =
      g 0 (erratum1_mem_nbrSet i 0) + g 1 (erratum1_mem_nbrSet i 1) := by
  let e : ↥(nbrSet erratum1Hpair i) ≃ Fin 2 :=
    ⟨Subtype.val, fun j ↦ ⟨j, erratum1_mem_nbrSet i j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e (fun j : ↥(nbrSet erratum1Hpair i) ↦ g j.1 j.2)
    (fun j ↦ g j (erratum1_mem_nbrSet i j)) (fun _ ↦ rfl), Fin.sum_univ_two]

/-- Exact subsystem decomposition of `erratum1F` into `erratum1Fsub` and `erratum1Hpair`. -/
theorem erratum1_hdecomp (z : EuclideanSpace ℝ (Fin 2)) (_hz : z ∈ daeManifold erratum1G)
    (i : Fin 2) (a : Fin (erratum1MSub i)) :
    MvPolynomial.eval z.ofLp (MvPolynomial.rename (erratum1Idx i) (erratum1Fsub i a) +
        fullInteractionPoly erratum1Idx erratum1Hpair i a) =
      MvPolynomial.eval z.ofLp (erratum1F (erratum1Idx i a)) := by
  rw [map_add, MvPolynomial.eval_rename, eval_fullInteractionPoly]
  have hidx : ∀ (i : Fin 2) (a : Fin 1), erratum1Idx i a = i := fun _ _ ↦ rfl
  fin_cases i <;> fin_cases a <;>
    simp [erratum1Fsub, erratum1F, erratum1Hpair, hidx, Fin.sum_univ_two]

private lemma erratum1Eps_strictAnti (i : Fin 2) : StrictAnti (erratum1Eps i) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    dsimp only [erratum1Eps]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow : (16 : ℝ) * (2 : ℝ) ^ k < 16 * (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; linarith
    have hinv : 1 / (16 * (2 : ℝ) ^ (k + 1)) < 1 / (16 * (2 : ℝ) ^ k) :=
      one_div_lt_one_div_of_lt (by positivity) hpow
    linarith

private lemma erratum1Eps_tendsto (i : Fin 2) :
    Tendsto (erratum1Eps i) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k)
      atTop (𝓝 ((1 / 2 : ℝ) + (1 / 16 : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  rw [mul_zero, add_zero] at hmul
  refine hmul.congr fun k ↦ ?_
  dsimp only [erratum1Eps]
  rw [div_pow, one_pow, one_div_mul_one_div]

private lemma erratum1_roa_compact (i : Fin 2) (c : ℝ) :
    IsCompact (roaSet (erratum1Gsub i)
      (fun w ↦ MvPolynomial.eval w.ofLp (erratum1V i)) c) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (Real.sqrt (max c 0)))
    ((isClosed_daeManifold _).inter (isClosed_Iic.preimage (continuous_eval_poly _)))
    fun w hw ↦ ?_
  rw [mem_roaSet_iff] at hw
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  have hnorm : ‖w‖ ^ 2 = MvPolynomial.eval w.ofLp (erratum1V i) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [erratum1V, sq_abs]
  rw [hnorm, Real.sq_sqrt (le_max_right c 0)]
  exact hw.2.trans (le_max_left c 0)

/-- Verification of every equilibrium, positive-definiteness, isolated stability, threshold
monotonicity/limit, and compactness hypothesis for the nonzero-limit counterexample. -/
theorem erratum1_hypotheses :
    evalVec erratum1F 0 = 0 ∧
      (∀ i : Fin 2, evalVec (erratum1Fsub i) 0 = 0) ∧
      (∀ i j : Fin 2, ∀ a : Fin (erratum1MSub i), MvPolynomial.eval 0 (erratum1Hpair i j a) = 0) ∧
      (∀ i : Fin 2, MvPolynomial.eval 0 (erratum1V i) = 0) ∧
      (∀ i : Fin 2, ∀ w : EuclideanSpace ℝ (Fin (erratum1MSub i)),
        w ≠ 0 → 0 < MvPolynomial.eval w.ofLp (erratum1V i)) ∧
      (∀ i : Fin 2, ∀ w : EuclideanSpace ℝ (Fin (erratum1MSub i)),
        w ≠ 0 → MvPolynomial.eval w.ofLp (polyLieDeriv (erratum1Fsub i) (erratum1V i)) < 0) ∧
      (∀ i : Fin 2, StrictAnti (erratum1Eps i)) ∧
      (∀ i : Fin 2, Tendsto (erratum1Eps i) atTop (𝓝 (1 / 2 : ℝ))) ∧
      ((1 / 2 : ℝ) ≠ 0) ∧
      (∀ i : Fin 2, ∀ k : ℕ, 0 < erratum1Eps i k) ∧
      (∀ i : Fin 2, erratum1Eps i 0 ≤ 1) ∧
      (∀ i : Fin 2, ∀ k : ℕ,
        IsCompact (stageSlice erratum1MSub erratum1Gsub erratum1Hpair erratum1V erratum1Eps i k)) ∧
      (∀ k : ℕ, IsCompact (stageSet erratum1Idx erratum1G erratum1V erratum1Eps k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, erratum1Eps_strictAnti, erratum1Eps_tendsto, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · rw [evalVec_eq_zero_iff]
    intro k; fin_cases k <;> simp [erratum1F]
  · intro i
    rw [evalVec_eq_zero_iff]
    intro a; fin_cases a; simp [erratum1Fsub]
  · intro i j a
    fin_cases a
    dsimp only [erratum1Hpair]
    split_ifs <;> simp
  · intro i; simp [erratum1V]
  · intro i w hw
    have hnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hnorm
    simpa [erratum1V, sq_abs] using hnorm
  · intro i w hw
    have hnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hnorm
    have hlie : MvPolynomial.eval w.ofLp (polyLieDeriv (erratum1Fsub i) (erratum1V i)) =
        -2 * (w.ofLp 0) ^ 2 := by
      rw [eval_polyLieDeriv_eq_sum, Fin.sum_univ_one]
      simp [erratum1V, erratum1Fsub]
      ring
    rw [hlie]
    have hsq : 0 < (w.ofLp 0) ^ 2 := by simpa [sq_abs] using hnorm
    linarith
  · intro i k
    dsimp only [erratum1Eps]
    positivity
  · intro i
    dsimp only [erratum1Eps]
    norm_num
  · intro i k
    exact isCompact_stageSlice fun j ↦ erratum1_roa_compact j.1 (erratum1Eps j.1 k)
  · intro k
    exact isCompact_stageSet
      (fun z _ i ↦ mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0)
      (fun a ↦ by fin_cases a <;> [exact ⟨0, 0, rfl⟩; exact ⟨1, 0, rfl⟩])
      (fun i ↦ erratum1_roa_compact i (erratum1Eps i k))

/-- Quantitative stage-slice bound `nbrDotV ≤ -247 / 256` on every slice `stageSlice ... i k`. -/
theorem erratum1_slice_le (i : Fin 2) (k : ℕ)
    {w : EuclideanSpace ℝ (Fin (mBar erratum1MSub erratum1Hpair i))}
    (hw : w ∈ stageSlice erratum1MSub erratum1Gsub erratum1Hpair erratum1V erratum1Eps i k) :
    MvPolynomial.eval w.ofLp (nbrDotV erratum1MSub erratum1Fsub erratum1Hpair erratum1V i) ≤
      (-247 / 256 : ℝ) := by
  rw [mem_stageSlice_iff] at hw
  have heps_lb : ∀ j : Fin 2, ∀ n : ℕ, (1 / 2 : ℝ) < erratum1Eps j n := fun _ n ↦ by
    dsimp only [erratum1Eps]
    have hpos : (0 : ℝ) < 1 / (16 * (2 : ℝ) ^ n) := by positivity
    linarith
  have heps_ub : ∀ j : Fin 2, ∀ n : ℕ, erratum1Eps j n ≤ (9 / 16 : ℝ) := fun j n ↦ by
    have hle : erratum1Eps j n ≤ erratum1Eps j 0 :=
      (erratum1Eps_strictAnti j).antitone (Nat.zero_le n)
    have h0 : erratum1Eps j 0 = 9 / 16 := by dsimp only [erratum1Eps]; norm_num
    linarith
  have heval_i : MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self erratum1Hpair i) w).ofLp
      (erratum1V i) =
      (nbrBlock i i (mem_nbrSet_self erratum1Hpair i) w 0) ^ 2 := by
    simp [erratum1V]
  have hu_lb : (1 / 2 : ℝ) ≤ (nbrBlock i i (mem_nbrSet_self erratum1Hpair i) w 0) ^ 2 :=
    (heps_lb i (k + 1)).le.trans (heval_i ▸ hw.1)
  have hu_ub : (nbrBlock i i (mem_nbrSet_self erratum1Hpair i) w 0) ^ 2 ≤ (9 / 16 : ℝ) :=
    (heval_i ▸ hw.2.1 ⟨i, mem_nbrSet_self erratum1Hpair i⟩).trans (heps_ub i k)
  let other : Fin 2 := if i = 0 then 1 else 0
  have hv_ub : (nbrBlock i other (erratum1_mem_nbrSet i other) w 0) ^ 2 ≤ (9 / 16 : ℝ) := by
    have hv := hw.2.1 ⟨other, erratum1_mem_nbrSet i other⟩
    have hv_eq : MvPolynomial.eval (nbrBlock i other (erratum1_mem_nbrSet i other) w).ofLp
        (erratum1V other) =
        (nbrBlock i other (erratum1_mem_nbrSet i other) w 0) ^ 2 := by
      simp [erratum1V]
    exact (hv_eq ▸ hv).trans (heps_ub other k)
  let u : ℝ := nbrBlock i i (mem_nbrSet_self erratum1Hpair i) w 0
  let v : ℝ := nbrBlock i other (erratum1_mem_nbrSet i other) w 0
  have hdot_eq : MvPolynomial.eval w.ofLp
      (nbrDotV erratum1MSub erratum1Fsub erratum1Hpair erratum1V i) =
      -2 * u ^ 2 + 4 * u * v * (1 - 2 * u ^ 2) ^ 2 := by
    rw [eval_nbrDotV, Fin.sum_univ_one]
    rw [erratum1_sum_nbr i (fun j hj ↦ if j = i then (0 : ℝ) else
      MvPolynomial.eval (Sum.elim (nbrBlock i i (mem_nbrSet_self erratum1Hpair i) w).ofLp
        (nbrBlock i j hj w).ofLp) (erratum1Hpair i j 0))]
    have hpd : MvPolynomial.pderiv (0 : Fin 1) (erratum1V i) = 2 * MvPolynomial.X 0 := by
      simp [erratum1V]
    rw [hpd]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · dsimp only [u, v, other]
      simp [erratum1Fsub, erratum1Hpair]
      ring
    · dsimp only [u, v, other]
      simp [erratum1Fsub, erratum1Hpair]
      ring
  rw [hdot_eq]
  have hq_nn : 0 ≤ (1 - 2 * u ^ 2) ^ 2 := sq_nonneg _
  have hq_le : (1 - 2 * u ^ 2) ^ 2 ≤ (1 / 64 : ℝ) := by
    have hprod : 0 ≤ ((1 / 8 : ℝ) + (1 - 2 * u ^ 2)) * ((1 / 8 : ℝ) - (1 - 2 * u ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have huv : 4 * u * v ≤ (9 / 4 : ℝ) := by nlinarith [sq_nonneg (u - v)]
  have hmul1 : 4 * u * v * (1 - 2 * u ^ 2) ^ 2 ≤ (9 / 4 : ℝ) * (1 - 2 * u ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right huv hq_nn
  linarith

/-- Strict stage-slice decay `nbrDotV < 0` on every slice `stageSlice ... i k`. -/
theorem erratum1_slice_neg (i : Fin 2) (k : ℕ)
    {w : EuclideanSpace ℝ (Fin (mBar erratum1MSub erratum1Hpair i))}
    (hw : w ∈ stageSlice erratum1MSub erratum1Gsub erratum1Hpair erratum1V erratum1Eps i k) :
    MvPolynomial.eval w.ofLp (nbrDotV erratum1MSub erratum1Fsub erratum1Hpair erratum1V i) < 0 :=
  lt_of_le_of_lt (erratum1_slice_le i k hw) (by norm_num)

private noncomputable def erratum1Field1D (u : ℝ) : ℝ :=
  -u + 2 * u * (1 - 2 * u ^ 2) ^ 2

private lemma locallyLipschitz_erratum1Field1D :
    LocallyLipschitzOn Set.univ erratum1Field1D := by
  have hcd : ContDiff ℝ ⊤ erratum1Field1D := by
    change ContDiff ℝ ⊤ (fun u : ℝ ↦ -u + 2 * u * (1 - 2 * u ^ 2) ^ 2)
    exact contDiff_id.neg.add
      ((contDiff_const.mul contDiff_id).mul
        ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).pow 2))
  exact (hcd.of_le (by simp)).locallyLipschitz.locallyLipschitzOn

private lemma erratum1_sol1D_pos {u₀ T : ℝ} (hu₀ : 0 < u₀) {x : ℝ → ℝ}
    (hx : ODE.IsLocalForwardODESol erratum1Field1D Set.univ u₀ T x) :
    ∀ t ∈ Set.Icc 0 T, 0 < x t := by
  intro t ht
  by_contra hle
  push Not at hle
  obtain ⟨tstar, htstar, hxtstar⟩ :=
    intermediate_value_Icc' ht.1 (hx.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))
      ⟨hle, by rw [hx.apply_zero]; exact hu₀.le⟩
  let y : ℝ → ℝ := fun s ↦ x (tstar - s)
  have hy_sol : ODE.IsLocalForwardODESol (fun u ↦ -erratum1Field1D u) Set.univ 0 tstar y := by
    refine ⟨htstar.1, by simp [y, hxtstar], fun _ _ ↦ Set.mem_univ _, fun s hs ↦ ?_⟩
    have hmaps : MapsTo (fun u : ℝ ↦ tstar - u) (Set.Icc 0 tstar) (Set.Icc 0 T) :=
      fun u hu ↦ ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, htstar.2, ht.2]⟩
    have hd : HasDerivWithinAt (fun u ↦ tstar - u) (-1) (Set.Icc 0 tstar) s :=
      ((hasDerivAt_id' s).const_sub tstar).hasDerivWithinAt
    simpa only [neg_mul, one_mul, Function.comp_def, smul_eq_mul, mul_neg, mul_one,
      neg_neg] using
      (hx.hasDerivWithinAt (hmaps hs)).scomp s hd hmaps
  have h0_sol : ODE.IsLocalForwardODESol (fun u ↦ -erratum1Field1D u) Set.univ 0 tstar
      (fun _ ↦ 0) :=
    ⟨htstar.1, rfl, fun _ _ ↦ Set.mem_univ _, fun s _ ↦ by
      have h0 : (fun u ↦ -erratum1Field1D u) 0 = 0 := by simp [erratum1Field1D]
      simpa only [h0] using hasDerivWithinAt_const s (Set.Icc 0 tstar) (0 : ℝ)⟩
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitz_erratum1Field1D.neg hy_sol h0_sol
  have hy_end : y tstar = 0 := heq ⟨htstar.1, le_rfl⟩
  dsimp only [y] at hy_end
  rw [sub_self, hx.apply_zero] at hy_end
  linarith

private lemma erratum1_sol1D_le_half {u₀ T : ℝ} (hu₀ : u₀ ≤ 1 / 2) {x : ℝ → ℝ}
    (hx : ODE.IsLocalForwardODESol erratum1Field1D Set.univ u₀ T x) :
    ∀ t ∈ Set.Icc 0 T, x t ≤ 1 / 2 := by
  let A : Set ℝ := {t ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 t, x s ≤ 1 / 2}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hx.nonneg⟩, fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    rw [hx.apply_zero]; exact hu₀⟩
  have hAbdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tstar : ℝ := sSup A
  have htstar_ge : 0 ≤ tstar := le_csSup hAbdd h0A
  have htstar_le : tstar ≤ T := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hpre : ∀ s ∈ Set.Ico 0 tstar, x s ≤ 1 / 2 := fun s hs ↦ by
    obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hs.2
    exact htA.2 s ⟨hs.1, hst.le⟩
  have hxtstar : x tstar ≤ 1 / 2 := by
    rcases htstar_ge.eq_or_lt with h0 | hpos
    · rw [← h0, hx.apply_zero]; exact hu₀
    · have : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      have hcont : ContinuousWithinAt x (Set.Ico 0 tstar) tstar :=
        (hx.continuousOn tstar ⟨htstar_ge, htstar_le⟩).mono fun _ hs ↦
          ⟨hs.1, hs.2.le.trans htstar_le⟩
      exact isClosed_Iic.mem_of_tendsto hcont (eventually_nhdsWithin_of_forall hpre)
  have htstarA : tstar ∈ A := ⟨⟨htstar_ge, htstar_le⟩, fun s hs ↦
    hs.2.eq_or_lt.elim (fun h ↦ h ▸ hxtstar) (fun h ↦ hpre s ⟨hs.1, h⟩)⟩
  suffices hT : T ∈ A from fun t ht ↦ hT.2 t ht
  by_contra hnot
  have htstar_lt : tstar < T := lt_of_le_of_ne htstar_le fun hEq ↦ hnot (hEq ▸ htstarA)
  rcases hxtstar.eq_or_lt with heq | hlt
  · have hderiv : HasDerivWithinAt x (-1 / 4) (Set.Ici tstar) tstar := by
      have hval : erratum1Field1D (x tstar) = -1 / 4 := by
        rw [heq]; norm_num [erratum1Field1D]
      simpa only [hval] using hx.hasDerivWithinAt_Ici ⟨htstar_ge, htstar_lt⟩
    have hslope : Tendsto (slope x tstar) (𝓝[>] tstar) (𝓝 (-1 / 4)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono tstar fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
    obtain ⟨δ, hδ, hneg⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hslope (Iio_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0)))
    let t₁ : ℝ := min T (tstar + δ / 2)
    have htstar_lt1 : tstar < t₁ := lt_min htstar_lt (by linarith)
    have ht₁A : t₁ ∈ A := ⟨⟨htstar_ge.trans htstar_lt1.le, min_le_left _ _⟩, fun s hs ↦ by
      rcases le_or_gt s tstar with hle | hgt
      · exact htstarA.2 s ⟨hs.1, hle⟩
      · have hsl : slope x tstar s < 0 := hneg ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          linarith [hs.2.trans (min_le_right _ _)], hgt⟩
        rw [slope_def_field] at hsl
        linarith [(div_neg_iff.mp hsl).elim (fun h ↦ by linarith [h.2, hgt]) (fun h ↦ h.1), heq]⟩
    exact not_lt_of_ge (le_csSup hAbdd ht₁A) htstar_lt1
  · have hcont : ContinuousWithinAt x (Set.Icc tstar T) tstar :=
      (hx.continuousOn tstar ⟨htstar_ge, htstar_le⟩).mono (Set.Icc_subset_Icc_left htstar_ge)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont (Iio_mem_nhds hlt))
    let t₁ : ℝ := min T (tstar + δ / 2)
    have htstar_lt1 : tstar < t₁ := lt_min htstar_lt (by linarith)
    have ht₁A : t₁ ∈ A := ⟨⟨htstar_ge.trans htstar_lt1.le, min_le_left _ _⟩, fun s hs ↦ by
      rcases le_or_gt s tstar with hle | hgt
      · exact htstarA.2 s ⟨hs.1, hle⟩
      · refine (hball ⟨?_, hgt.le, hs.2.trans (min_le_left _ _)⟩).le
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [hs.2.trans (min_le_right _ _)]⟩
    exact not_lt_of_ge (le_csSup hAbdd ht₁A) htstar_lt1

/-- For every `δ > 0`, there exists a trajectory of `erratum1F` starting within `δ` of the origin
that leaves the `1 / 4`-ball at some finite time `T ≥ 0`. -/
theorem erratum1_instability_traj {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₀ ∈ daeManifold erratum1G, dist z₀ 0 < δ ∧
      ∃ z : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol (evalVec erratum1F) (daeManifold erratum1G) z₀ z ∧
        ∃ T ≥ (0 : ℝ), (1 / 4 : ℝ) ≤ dist (z T) 0 := by
  let u₀ : ℝ := min (δ / 4) (1 / 8)
  have hu₀_pos : 0 < u₀ := lt_min (by positivity) (by norm_num)
  have hu₀_le_delta : u₀ ≤ δ / 4 := min_le_left _ _
  have hu₀_le_eighth : u₀ ≤ 1 / 8 := min_le_right _ _
  have hu₀_le_half : u₀ ≤ 1 / 2 := hu₀_le_eighth.trans (by norm_num)
  obtain ⟨u, hu_sol, hu_trap⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    (K := Set.Icc (0 : ℝ) (1 / 2)) isOpen_univ locallyLipschitz_erratum1Field1D isCompact_Icc
    (Set.subset_univ _) ⟨hu₀_pos.le, hu₀_le_half⟩
    fun T _ x hx t ht ↦
      ⟨(erratum1_sol1D_pos hu₀_pos hx t ht).le, erratum1_sol1D_le_half hu₀_le_half hx t ht⟩
  let e₁₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u t • e₁₁
  let z₀ : EuclideanSpace ℝ (Fin 2) := z 0
  have hz_sol : ODE.IsGlobalForwardODESol (evalVec erratum1F) (daeManifold erratum1G) z₀ z := by
    refine ⟨rfl, fun _ _ ↦ mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0, fun t ht ↦ ?_⟩
    have hcomp := (ContinuousLinearMap.toSpanSingleton ℝ e₁₁).hasFDerivAt.comp_hasDerivWithinAt t
      (hu_sol.hasDerivWithinAt ht)
    have hderiv_eq : erratum1Field1D (u t) • e₁₁ = evalVec erratum1F (z t) := by
      ext k
      fin_cases k <;> simp [z, e₁₁, erratum1F, erratum1Field1D]
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, hderiv_eq] using
      hcomp
  have hz₀_dist : dist z₀ 0 < δ := by
    rw [dist_zero_right]
    have hsq : ‖z₀‖ ^ 2 < (δ / 2) ^ 2 := by
      have hn : ‖z₀‖ ^ 2 = 2 * u₀ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [z₀, z, e₁₁, hu_sol.apply_zero, sq_abs]
        ring
      have h2 : 2 * u₀ ^ 2 < 4 * u₀ ^ 2 := by nlinarith [sq_pos_of_pos hu₀_pos]
      have h4 : 4 * u₀ ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith
      linarith
    have hnorm_lt : ‖z₀‖ < δ / 2 := by
      have hnonneg : 0 ≤ δ / 2 := by positivity
      exact lt_of_pow_lt_pow_left₀ 2 hnonneg hsq
    linarith
  refine ⟨z₀, mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0, hz₀_dist, z, hz_sol, ?_⟩
  by_contra hstay
  push Not at hstay
  have hu_pos : ∀ t ≥ (0 : ℝ), 0 < u t := fun t ht ↦
    erratum1_sol1D_pos hu₀_pos (hu_sol.restrict_Icc ht) t ⟨ht, le_rfl⟩
  have hu_lt : ∀ t ≥ (0 : ℝ), u t < 1 / 4 := fun t ht ↦ by
    have hle : u t ≤ ‖z t‖ := by
      have h0 := PiLp.norm_apply_le (z t) 0
      have hcoord : ‖z t 0‖ = |u t| := by simp [z, e₁₁]
      rw [hcoord] at h0
      exact (le_abs_self _).trans h0
    have hd : ‖z t‖ < 1 / 4 := by simpa only [dist_zero_right] using hstay t ht
    linarith
  let φ : ℝ → ℝ := fun t ↦ u t * Real.exp ((-1 / 2 : ℝ) * t)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
    hu_sol.continuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hφ_cont
      (f' := fun t ↦ (erratum1Field1D (u t) - (1 / 2 : ℝ) * u t) * Real.exp ((-1 / 2 : ℝ) * t))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((-1 / 2 : ℝ) * s))
          (Real.exp ((-1 / 2 : ℝ) * t) * (-1 / 2 : ℝ)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-1 / 2 : ℝ)).exp
      have hmul := (hu_sol.hasDerivWithinAt ht.le).mul hexp.hasDerivWithinAt
      refine (hmul.congr_deriv ?_).mono interior_subset
      ring
    · rw [interior_Ici] at ht
      have hlt := hu_lt t ht.le
      have hpos := hu_pos t ht.le
      have hsq : (u t) ^ 2 ≤ (1 / 16 : ℝ) := by nlinarith
      have hsq2 : (3 / 4 : ℝ) ≤ (1 - 2 * (u t) ^ 2) ^ 2 := by nlinarith
      have hdiff : 0 ≤ erratum1Field1D (u t) - (1 / 2 : ℝ) * u t := by
        have hfac : erratum1Field1D (u t) - (1 / 2 : ℝ) * u t =
            u t * (2 * (1 - 2 * (u t) ^ 2) ^ 2 - 3 / 2) := by
          dsimp only [erratum1Field1D]; ring
        rw [hfac]
        exact mul_nonneg hpos.le (by linarith)
      exact mul_nonneg hdiff (Real.exp_pos _).le
  have hlim : Tendsto (fun t : ℝ ↦ u₀ * Real.exp ((1 / 2 : ℝ) * t)) atTop atTop :=
    Tendsto.const_mul_atTop hu₀_pos
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id))
  obtain ⟨T, hT⟩ :=
    ((hlim.eventually_gt_atTop (1 / 4 : ℝ)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hmono_T := hφ_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hT.2 hT.2
  have hφ0 : φ 0 = u₀ := by simp [φ, hu_sol.apply_zero]
  rw [hφ0] at hmono_T
  have hlower : u₀ * Real.exp ((1 / 2 : ℝ) * T) ≤ u T := by
    have heq : (-1 / 2 : ℝ) * T = -((1 / 2 : ℝ) * T) := by ring
    dsimp only [φ] at hmono_T
    rw [heq, Real.exp_neg] at hmono_T
    exact (le_div_iff₀ (Real.exp_pos _)).mp (by simpa only [div_eq_mul_inv] using hmono_T)
  linarith [hu_lt T hT.2, hT.1]

/-- Failure of Lyapunov stability at the origin when stage thresholds converge to `1 / 2 ≠ 0`. -/
theorem erratum1_not_lyapunovStable :
    ¬ ODE.IsLyapunovStableOn (evalVec erratum1F) (daeManifold erratum1G) 0 := by
  intro hstab
  rw [ODE.isLyapunovStableOn_iff] at hstab
  obtain ⟨δ, hδ, hbound⟩ := hstab (1 / 4) (by norm_num)
  obtain ⟨z₀, hz₀G, hdist, z, hz_sol, T, hT0, hT_ge⟩ := erratum1_instability_traj hδ
  linarith [hbound z₀ hz₀G hdist z hz_sol T hT0]

/-- Repaired stability guarantee: the coupled system is set-asymptotically stable toward the
nonempty compact residual set `limitResidualSet erratum1Idx erratum1G erratum1V (fun _ ↦ 1 / 2)`. -/
theorem erratum1_repaired_setAsympStable :
    ODE.IsSetAsympStableOn (evalVec erratum1F) (daeManifold erratum1G)
      (limitResidualSet erratum1Idx erratum1G erratum1V (fun _ ↦ 1 / 2)) := by
  have hhyps := erratum1_hypotheses
  exact (setAsympStable_of_vectorLyapunov_tendsto_limit (S := 2) (m := 2) (q := 0)
    (F := erratum1F) (G := erratum1G) (idx := erratum1Idx) (Fsub := erratum1Fsub)
    (Gsub := erratum1Gsub) (Hpair := erratum1Hpair) (V := erratum1V) (eps := erratum1Eps)
    (epsStar := fun _ ↦ 1 / 2)
    erratum1_hdecomp
    (fun _ _ _ ↦ mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0)
    erratum1Eps_strictAnti
    erratum1Eps_tendsto
    erratum1_slice_neg
    (hhyps.2.2.2.2.2.2.2.2.2.2.2.2 0)
    hhyps.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨0, mem_limitResidualSet_iff.mpr ⟨mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0, fun i ↦ by
      simp [erratum1V]⟩⟩).1

end Erratum1

/-! ## 2. Erratum 2: Non-Openness of Semi-Algebraic Domains and ROA Subset Tautology -/

section Erratum2

/-- For every positive ambient dimension `m > 0`, positive definite `p` vanishing at `0`,
`G(0) = 0`, and `β > 0`, the semi-algebraic domain `semiAlgebraicDomain G p β` is not open in
`EuclideanSpace ℝ (Fin m)`. -/
theorem erratum2_semiAlgebraicDomain_not_open {m q : ℕ} (hm : 0 < m)
    (G : Fin q → MvPolynomial (Fin m) ℝ) (p : MvPolynomial (Fin m) ℝ) (β : ℝ)
    (hG0 : evalVec G 0 = 0) (hp0 : MvPolynomial.eval 0 p = 0)
    (hp_pos : ∀ z : EuclideanSpace ℝ (Fin m), z ≠ 0 → 0 < MvPolynomial.eval z.ofLp p)
    (hβ : 0 < β) :
    ¬ IsOpen (semiAlgebraicDomain G p β) := by
  intro hopen
  let D : Set (EuclideanSpace ℝ (Fin m)) := semiAlgebraicDomain G p β
  have hclopen : IsClopen D := ⟨isClosed_semiAlgebraicDomain G p β, hopen⟩
  have h0D : (0 : EuclideanSpace ℝ (Fin m)) ∈ D := by
    refine mem_semiAlgebraicDomain_iff.mpr ⟨sub_nonneg.mpr ?_, mem_daeManifold_iff.mpr hG0⟩
    rw [show (0 : EuclideanSpace ℝ (Fin m)).ofLp = 0 from rfl, hp0]
    exact hβ.le
  have hD_univ : D = Set.univ := (isClopen_iff.mp hclopen).resolve_left fun hemp ↦ by
    rw [hemp] at h0D; exact h0D
  let i₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm (fun k ↦ if k = i₀ then 1 else 0)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i₀) h0
    simp [e₀] at hcoord
  let P₁ : Polynomial ℝ :=
    MvPolynomial.aeval (fun k : Fin m ↦ if k = i₀ then Polynomial.X else 0) p
  have hpoly : ∀ (q : MvPolynomial (Fin m) ℝ) (t : ℝ),
      Polynomial.eval t
          (MvPolynomial.aeval (fun k : Fin m ↦ if k = i₀ then Polynomial.X else 0) q) =
        MvPolynomial.eval (t • e₀).ofLp q := fun q t ↦ by
    have hsmul : (t • e₀).ofLp = fun k : Fin m ↦ if k = i₀ then t else 0 := by
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, e₀]
      change t * (if k = i₀ then (1 : ℝ) else 0) = if k = i₀ then t else 0
      split_ifs <;> ring
    rw [hsmul]
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X p₁ k ih =>
      simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, ih, eval_X]
      split_ifs <;> simp
  have hP₁_eval : ∀ t : ℝ, P₁.eval t = MvPolynomial.eval (t • e₀).ofLp p := hpoly p
  have hP₁_zero : P₁.eval 0 = 0 := by
    rw [hP₁_eval 0, zero_smul]
    exact hp0
  have hP₁_one : 0 < P₁.eval 1 := by
    rw [hP₁_eval 1, one_smul]
    exact hp_pos e₀ he₀_ne
  have hP₁_natDeg : P₁.natDegree ≠ 0 := fun hdeg ↦ by
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have h01 : P₁.eval 1 = P₁.eval 0 := by rw [hconst]; simp
    linarith
  have hP₁_deg : 0 < P₁.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hP₁_natDeg)
  obtain ⟨t, ht_gt, ht_ge⟩ :=
    ((Polynomial.abs_tendsto_atTop hP₁_deg).eventually_gt_atTop β).and
      (eventually_ge_atTop (1 : ℝ)) |>.exists
  have hte₀_ne : t • e₀ ≠ 0 := smul_ne_zero (by linarith) he₀_ne
  have hP₁_pos : 0 < P₁.eval t := (hP₁_eval t).symm ▸ hp_pos (t • e₀) hte₀_ne
  rw [abs_of_pos hP₁_pos] at ht_gt
  have ht_mem : t • e₀ ∈ D := hD_univ ▸ Set.mem_univ _
  have hle : MvPolynomial.eval (t • e₀).ofLp p ≤ β :=
    sub_nonneg.mp (mem_semiAlgebraicDomain_iff.mp ht_mem).1
  rw [← hP₁_eval t] at hle
  linarith

/-- Tautology of the subset condition `{z ∈ D | V(z) ≤ γ} ⊆ D`: it holds unconditionally for all
polynomials and all levels `γ : ℝ`, so `roaSet G V γ ⊆ semiAlgebraicDomain G p β` is required to
confine the ROA inside `D`. -/
theorem erratum2_roa_tautology {m q : ℕ} (G : Fin q → MvPolynomial (Fin m) ℝ)
    (p V : MvPolynomial (Fin m) ℝ) (β γ : ℝ) :
    {z ∈ semiAlgebraicDomain G p β | MvPolynomial.eval z.ofLp V ≤ γ} ⊆
      semiAlgebraicDomain G p β :=
  fun _ hz ↦ hz.1

end Erratum2

/-! ## 3. Erratum 3: Zero-Margin Stage-Slice SOS Feasibility Allows Stalling at Nonzero Points -/

section Erratum3

/-- Subsystem state dimensions for the zero-margin SOS counterexample (`m₀ = m₁ = 1`). -/
abbrev erratum3MSub : Fin 2 → ℕ := fun _ ↦ 1

/-- Subsystem algebraic constraint counts (`p₀ = p₁ = 0`). -/
abbrev erratum3PSub : Fin 2 → ℕ := fun _ ↦ 0

/-- Disjoint subsystem coordinate embeddings into `Fin 2`. -/
def erratum3Idx (i : Fin 2) : Fin (erratum3MSub i) ↪ Fin 2 :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Empty full-system algebraic constraint tuple (`q = 0`). -/
noncomputable def erratum3G : Fin 0 → MvPolynomial (Fin 2) ℝ := Fin.elim0

/-- Empty subsystem algebraic constraint tuple (`p_i = 0`). -/
noncomputable def erratum3Gsub (i : Fin 2) :
    Fin (erratum3PSub i) → MvPolynomial (Fin (erratum3MSub i)) ℝ :=
  Fin.elim0

/-- Isolated stable subsystem dynamics `F_i(z_i) = -z_i`. -/
noncomputable def erratum3Fsub (_i : Fin 2) (_ : Fin (erratum3MSub _i)) :
    MvPolynomial (Fin (erratum3MSub _i)) ℝ :=
  -MvPolynomial.X 0

/-- Pairwise interaction `H_{ij}(z_i, z_j) = z_i z_j^2` for `i ≠ j`. -/
noncomputable def erratum3Hpair (i j : Fin 2) (_ : Fin (erratum3MSub i)) :
    MvPolynomial (Fin (erratum3MSub i) ⊕ Fin (erratum3MSub j)) ℝ :=
  if i = j then 0 else MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) ^ 2

/-- Full coupled polynomial vector field on `ℝ^2` with nonzero equilibrium `(1, 1)`. -/
noncomputable def erratum3F : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2,
    -MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2]

/-- Quadratic subsystem Lyapunov polynomials `V_i(z_i) = z_i^2`. -/
noncomputable def erratum3V : (i : Fin 2) → MvPolynomial (Fin (erratum3MSub i)) ℝ :=
  fun _ ↦ MvPolynomial.X 0 ^ 2

/-- Strictly decreasing stage thresholds `ε_i^k = 2^{-k} → 0`. -/
noncomputable def erratum3Eps : Fin 2 → ℕ → ℝ :=
  fun _ k ↦ (1 / 2 : ℝ) ^ k

private lemma erratum3_mem_nbrSet (i j : Fin 2) : j ∈ nbrSet erratum3Hpair i := by
  let z1 : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  fin_cases i <;> fin_cases j
  · exact mem_nbrSet_self erratum3Hpair 0
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z1, z1, 0, by simp [erratum3Hpair, z1]⟩)
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z1, z1, 0, by simp [erratum3Hpair, z1]⟩)
  · exact mem_nbrSet_self erratum3Hpair 1

private lemma erratum3_sum_nbr {α : Type*} [AddCommMonoid α] (i : Fin 2)
    (g : (j : Fin 2) → j ∈ nbrSet erratum3Hpair i → α) :
    (∑ j : ↥(nbrSet erratum3Hpair i), g j.1 j.2) =
      g 0 (erratum3_mem_nbrSet i 0) + g 1 (erratum3_mem_nbrSet i 1) := by
  let e : ↥(nbrSet erratum3Hpair i) ≃ Fin 2 :=
    ⟨Subtype.val, fun j ↦ ⟨j, erratum3_mem_nbrSet i j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e (fun j : ↥(nbrSet erratum3Hpair i) ↦ g j.1 j.2)
    (fun j ↦ g j (erratum3_mem_nbrSet i j)) (fun _ ↦ rfl), Fin.sum_univ_two]

/-- Exact subsystem decomposition of `erratum3F` into `erratum3Fsub` and `erratum3Hpair`. -/
theorem erratum3_hdecomp (z : EuclideanSpace ℝ (Fin 2)) (_hz : z ∈ daeManifold erratum3G)
    (i : Fin 2) (a : Fin (erratum3MSub i)) :
    MvPolynomial.eval z.ofLp (MvPolynomial.rename (erratum3Idx i) (erratum3Fsub i a) +
        fullInteractionPoly erratum3Idx erratum3Hpair i a) =
      MvPolynomial.eval z.ofLp (erratum3F (erratum3Idx i a)) := by
  rw [map_add, MvPolynomial.eval_rename, eval_fullInteractionPoly]
  have hidx : ∀ (i : Fin 2) (a : Fin 1), erratum3Idx i a = i := fun _ _ ↦ rfl
  fin_cases i <;> fin_cases a <;>
    simp [erratum3Fsub, erratum3F, erratum3Hpair, hidx, Fin.sum_univ_two]

private lemma erratum3_roa_compact (i : Fin 2) (c : ℝ) :
    IsCompact (roaSet (erratum3Gsub i)
      (fun w ↦ MvPolynomial.eval w.ofLp (erratum3V i)) c) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (Real.sqrt (max c 0)))
    ((isClosed_daeManifold _).inter (isClosed_Iic.preimage (continuous_eval_poly _)))
    fun w hw ↦ ?_
  rw [mem_roaSet_iff] at hw
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  have hnorm : ‖w‖ ^ 2 = MvPolynomial.eval w.ofLp (erratum3V i) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [erratum3V, sq_abs]
  rw [hnorm, Real.sq_sqrt (le_max_right c 0)]
  exact hw.2.trans (le_max_left c 0)

/-- Verification of every standing equilibrium, isolated stability, threshold convergence, and
compactness hypothesis for the zero-margin SOS counterexample. -/
theorem erratum3_hypotheses :
    evalVec erratum3F 0 = 0 ∧
      (∀ i : Fin 2, evalVec (erratum3Fsub i) 0 = 0) ∧
      (∀ i j : Fin 2, ∀ a : Fin (erratum3MSub i), MvPolynomial.eval 0 (erratum3Hpair i j a) = 0) ∧
      (∀ i : Fin 2, MvPolynomial.eval 0 (erratum3V i) = 0) ∧
      (∀ i : Fin 2, ∀ w : EuclideanSpace ℝ (Fin (erratum3MSub i)),
        w ≠ 0 → 0 < MvPolynomial.eval w.ofLp (erratum3V i)) ∧
      (∀ i : Fin 2, ∀ w : EuclideanSpace ℝ (Fin (erratum3MSub i)),
        w ≠ 0 → MvPolynomial.eval w.ofLp (polyLieDeriv (erratum3Fsub i) (erratum3V i)) < 0) ∧
      (∀ i : Fin 2, StrictAnti (erratum3Eps i)) ∧
      (∀ i : Fin 2, Tendsto (erratum3Eps i) atTop (𝓝 (0 : ℝ))) ∧
      (∀ i : Fin 2, ∀ k : ℕ, 0 < erratum3Eps i k) ∧
      (∀ i : Fin 2, erratum3Eps i 0 = 1) ∧
      (∀ i : Fin 2, ∀ k : ℕ,
        IsCompact (stageSlice erratum3MSub erratum3Gsub erratum3Hpair erratum3V erratum3Eps i k)) ∧
      (∀ k : ℕ, IsCompact (stageSet erratum3Idx erratum3G erratum3V erratum3Eps k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalVec_eq_zero_iff]
    intro k; fin_cases k <;> simp [erratum3F]
  · intro i
    rw [evalVec_eq_zero_iff]
    intro a; fin_cases a; simp [erratum3Fsub]
  · intro i j a
    fin_cases a
    dsimp only [erratum3Hpair]
    split_ifs <;> simp
  · intro i; simp [erratum3V]
  · intro i w hw
    have hnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hnorm
    simpa [erratum3V, sq_abs] using hnorm
  · intro i w hw
    have hnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hnorm
    have hlie : MvPolynomial.eval w.ofLp (polyLieDeriv (erratum3Fsub i) (erratum3V i)) =
        -2 * (w.ofLp 0) ^ 2 := by
      rw [eval_polyLieDeriv_eq_sum, Fin.sum_univ_one]
      simp [erratum3V, erratum3Fsub]
      ring
    rw [hlie]
    have hsq : 0 < (w.ofLp 0) ^ 2 := by simpa [sq_abs] using hnorm
    linarith
  · intro i
    exact strictAnti_nat_of_succ_lt fun k ↦ by
      simpa [erratum3Eps] using pow_lt_pow_right_of_lt_one₀ (a := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (Nat.lt_succ_self k)
  · intro i
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro i k
    dsimp only [erratum3Eps]
    positivity
  · intro i; simp [erratum3Eps]
  · intro i k
    exact isCompact_stageSlice fun j ↦ erratum3_roa_compact j.1 (erratum3Eps j.1 k)
  · intro k
    exact isCompact_stageSet
      (fun z _ i ↦ mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0)
      (fun a ↦ by fin_cases a <;> [exact ⟨0, 0, rfl⟩; exact ⟨1, 0, rfl⟩])
      (fun i ↦ erratum3_roa_compact i (erratum3Eps i k))

/-- Zero-margin SOS feasibility holds at every stage `k` and subsystem `i` when `η = 0`. -/
theorem erratum3_sos_zero_margin (i : Fin 2) (k : ℕ) :
    stageSliceSOSSynth erratum3MSub erratum3Fsub erratum3Gsub erratum3Hpair erratum3V
      erratum3Eps i k 0 := by
  have hb_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hc_nn : 0 ≤ 2 * (1 - (1 / 2 : ℝ) ^ k) := by linarith
  have hpd : ∀ j : Fin 2, MvPolynomial.pderiv (0 : Fin 1) (erratum3V j) = 2 * MvPolynomial.X 0 :=
    fun _ ↦ by simp [erratum3V]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · let h0 := erratum3_mem_nbrSet 0 0
    let x₀ := liftSubPoly erratum3MSub erratum3Hpair 0 0 h0 (MvPolynomial.X 0)
    let σ_fin : Fin 2 → MvPolynomial (Fin (mBar erratum3MSub erratum3Hpair 0)) ℝ :=
      ![0, 2 * x₀ ^ 2]
    let lam_fin : (j : Fin 2) → Fin (erratum3PSub j) →
        MvPolynomial (Fin (mBar erratum3MSub erratum3Hpair 0)) ℝ :=
      fun _ ↦ Fin.elim0
    refine stageSliceSOSSynth_iff.mpr ⟨0, fun j ↦ σ_fin j.1, fun j r ↦ lam_fin j.1 r,
      IsSumSq.zero, fun j ↦ ?_, mem_sosCone_iff.mpr ?_⟩
    · rcases j with ⟨j, _⟩; fin_cases j
      · exact IsSumSq.zero
      · exact isSumSq_const_mul (by norm_num) (IsSquare.sq _).isSumSq
    · have hsq : IsSumSq (C (2 * (1 - (1 / 2 : ℝ) ^ k)) * x₀ ^ 2) :=
        isSumSq_const_mul hc_nn (IsSquare.sq _).isSumSq
      refine (congrArg IsSumSq ?_).mpr hsq
      apply MvPolynomial.funext; intro u
      let w : EuclideanSpace ℝ (Fin (mBar erratum3MSub erratum3Hpair 0)) :=
        (EuclideanSpace.equiv _ ℝ).symm u
      change MvPolynomial.eval w.ofLp _ = MvPolynomial.eval w.ofLp _
      dsimp only [erratum3Eps]
      simp only [map_sub, map_neg, map_zero, zero_mul, sub_zero, map_mul, map_sum, eval_C,
        eval_nbrDotV, Fin.sum_univ_one, hpd]
      rw [erratum3_sum_nbr 0 (fun j hj ↦ MvPolynomial.eval w.ofLp (σ_fin j) * ((1 / 2 : ℝ) ^ k -
          MvPolynomial.eval w.ofLp (liftSubPoly erratum3MSub erratum3Hpair 0 j hj (erratum3V j)))),
        erratum3_sum_nbr 0 (fun j hj ↦ ∑ r : Fin (erratum3PSub j),
          MvPolynomial.eval w.ofLp (lam_fin j r) *
            MvPolynomial.eval w.ofLp (liftSubPoly erratum3MSub erratum3Hpair 0 j hj
              (erratum3Gsub j r))),
        erratum3_sum_nbr 0 (fun j hj ↦ if j = 0 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
          (nbrBlock 0 0 h0 w).ofLp (nbrBlock 0 j hj w).ofLp) (erratum3Hpair 0 j 0))]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, σ_fin, x₀, erratum3V,
        erratum3Fsub, erratum3Hpair, eval_liftSubPoly, eval_X, nbrBlock_ofLp, Sum.elim_inl,
        Sum.elim_inr, map_zero, map_neg, map_mul, map_pow, map_ofNat, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  · let h1 := erratum3_mem_nbrSet 1 1
    let x₁ := liftSubPoly erratum3MSub erratum3Hpair 1 1 h1 (MvPolynomial.X 0)
    let σ_fin : Fin 2 → MvPolynomial (Fin (mBar erratum3MSub erratum3Hpair 1)) ℝ :=
      ![2 * x₁ ^ 2, 0]
    let lam_fin : (j : Fin 2) → Fin (erratum3PSub j) →
        MvPolynomial (Fin (mBar erratum3MSub erratum3Hpair 1)) ℝ :=
      fun _ ↦ Fin.elim0
    refine stageSliceSOSSynth_iff.mpr ⟨0, fun j ↦ σ_fin j.1, fun j r ↦ lam_fin j.1 r,
      IsSumSq.zero, fun j ↦ ?_, mem_sosCone_iff.mpr ?_⟩
    · rcases j with ⟨j, _⟩; fin_cases j
      · exact isSumSq_const_mul (by norm_num) (IsSquare.sq _).isSumSq
      · exact IsSumSq.zero
    · have hsq : IsSumSq (C (2 * (1 - (1 / 2 : ℝ) ^ k)) * x₁ ^ 2) :=
        isSumSq_const_mul hc_nn (IsSquare.sq _).isSumSq
      refine (congrArg IsSumSq ?_).mpr hsq
      apply MvPolynomial.funext; intro u
      let w : EuclideanSpace ℝ (Fin (mBar erratum3MSub erratum3Hpair 1)) :=
        (EuclideanSpace.equiv _ ℝ).symm u
      change MvPolynomial.eval w.ofLp _ = MvPolynomial.eval w.ofLp _
      dsimp only [erratum3Eps]
      simp only [map_sub, map_neg, map_zero, zero_mul, sub_zero, map_mul, map_sum, eval_C,
        eval_nbrDotV, Fin.sum_univ_one, hpd]
      rw [erratum3_sum_nbr 1 (fun j hj ↦ MvPolynomial.eval w.ofLp (σ_fin j) * ((1 / 2 : ℝ) ^ k -
          MvPolynomial.eval w.ofLp (liftSubPoly erratum3MSub erratum3Hpair 1 j hj (erratum3V j)))),
        erratum3_sum_nbr 1 (fun j hj ↦ ∑ r : Fin (erratum3PSub j),
          MvPolynomial.eval w.ofLp (lam_fin j r) *
            MvPolynomial.eval w.ofLp (liftSubPoly erratum3MSub erratum3Hpair 1 j hj
              (erratum3Gsub j r))),
        erratum3_sum_nbr 1 (fun j hj ↦ if j = 1 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
          (nbrBlock 1 1 h1 w).ofLp (nbrBlock 1 j hj w).ofLp) (erratum3Hpair 1 j 0))]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, σ_fin, x₁, erratum3V,
        erratum3Fsub, erratum3Hpair, eval_liftSubPoly, eval_X, nbrBlock_ofLp, Sum.elim_inl,
        Sum.elim_inr, map_zero, map_neg, map_mul, map_pow, map_ofNat, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring

/-- At `z₁ = (1, 1) ∈ stageSet ... 0`, `nbrProj` lies in `stageSlice ... 0 0` yet `nbrDotV`
vanishes and the constant curve `fun _ ↦ z₁` is a global forward ODE solution not converging to
the origin. -/
theorem erratum3_not_neg_on_slice :
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    z₁ ∈ stageSet erratum3Idx erratum3G erratum3V erratum3Eps 0 ∧
      nbrProj (Hpair := erratum3Hpair) erratum3Idx 0 z₁ ∈
        stageSlice erratum3MSub erratum3Gsub erratum3Hpair erratum3V erratum3Eps 0 0 ∧
      MvPolynomial.eval (nbrProj (Hpair := erratum3Hpair) erratum3Idx 0 z₁).ofLp
        (nbrDotV erratum3MSub erratum3Fsub erratum3Hpair erratum3V 0) = 0 ∧
      ODE.IsGlobalForwardODESol (evalVec erratum3F) (daeManifold erratum3G) z₁ (fun _ ↦ z₁) ∧
      ¬ Tendsto (fun _ : ℝ ↦ z₁) atTop (𝓝 0) := by
  intro z₁
  have hz₁_dae : z₁ ∈ daeManifold erratum3G := mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0
  have hz₁_V : ∀ i : Fin 2, MvPolynomial.eval (subProj (erratum3Idx i) z₁).ofLp (erratum3V i) = 1 :=
    fun i ↦ by fin_cases i <;> simp [erratum3V, erratum3Idx, z₁]
  have hz₁_F : evalVec erratum3F z₁ = 0 := by
    rw [evalVec_eq_zero_iff]
    intro k; fin_cases k <;> simp [erratum3F, z₁]
  have hmem_stage : z₁ ∈ stageSet erratum3Idx erratum3G erratum3V erratum3Eps 0 :=
    mem_stageSet_iff.mpr ⟨hz₁_dae, fun i ↦ by rw [hz₁_V i]; simp [erratum3Eps]⟩
  have hmem_slice : nbrProj (Hpair := erratum3Hpair) erratum3Idx 0 z₁ ∈
      stageSlice erratum3MSub erratum3Gsub erratum3Hpair erratum3V erratum3Eps 0 0 := by
    refine mem_stageSlice_iff.mpr ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [nbrBlock_nbrProj, hz₁_V 0]; simp [erratum3Eps]; norm_num
    · rw [nbrBlock_nbrProj, hz₁_V j.1]; simp [erratum3Eps]
    · exact mem_daeManifold_iff_eval.mpr fun r ↦ r.elim0
  have hdot_zero : MvPolynomial.eval (nbrProj (Hpair := erratum3Hpair) erratum3Idx 0 z₁).ofLp
      (nbrDotV erratum3MSub erratum3Fsub erratum3Hpair erratum3V 0) = 0 := by
    rw [eval_nbrDotV_nbrProj erratum3_hdecomp hz₁_dae 0, hz₁_F, subProj_zero, map_zero]
  have hsol : ODE.IsGlobalForwardODESol (evalVec erratum3F) (daeManifold erratum3G) z₁
      (fun _ ↦ z₁) :=
    ⟨rfl, fun _ _ ↦ hz₁_dae, fun t _ ↦ by
      rw [hz₁_F]; exact hasDerivWithinAt_const t (Set.Ici 0) z₁⟩
  have hnot_lim : ¬ Tendsto (fun _ : ℝ ↦ z₁) atTop (𝓝 0) := fun hlim ↦ by
    have hz0 : z₁ = 0 := tendsto_const_nhds_iff.mp hlim
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz0
    simp [z₁] at h0
  exact ⟨hmem_stage, hmem_slice, hdot_zero, hsol, hnot_lim⟩

/-- Sharpness of the positive-margin repair (`stageSlice_neg_of_sos`): no `η > 0` admits a
feasible `stageSliceSOSSynth` certificate on the first slice of `erratum3`. -/
theorem erratum3_no_pos_margin_sos :
    ¬ ∃ η > (0 : ℝ), stageSliceSOSSynth erratum3MSub erratum3Fsub erratum3Gsub erratum3Hpair
      erratum3V erratum3Eps 0 0 η := by
  rintro ⟨η, hη, hsos⟩
  obtain ⟨_, hslice, hdot_zero, _, _⟩ := erratum3_not_neg_on_slice
  have hlt := stageSlice_neg_of_sos hη hsos hslice
  linarith

end Erratum3

end Papers.arxiv_1503_07541
