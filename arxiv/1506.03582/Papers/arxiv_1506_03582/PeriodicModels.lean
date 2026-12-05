module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xifeng Su, Rafael de la Llave, "A
   continuous family of equilibria in ferromagnetic media are ground states", arXiv:1506.03582
   (v1), https://arxiv.org/abs/1506.03582. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_1506_03582.MainTheorem
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Translation-Invariant Periodic Models and Hull Foliations

This module formalizes Section 3.1 ("General one-dimensional periodic models", Theorem 14) of
Xifeng Su and Rafael de la Llave (`arXiv:1506.03582v1`) under standard Lean axioms. (A concrete
non-flat nonlinear non-vacuity witness on `ℤ` is constructed separately in
`PeriodicWitness.lean`.)

## Main declarations

* `Papers.arxiv_1506_03582.periodic1DPotential`: embedding of a translation-invariant 1D
  interaction family `H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ` into `InteractionPotential ℤ`.
* `Papers.arxiv_1506_03582.IsDiagonallyPeriodic1D`: diagonal `1`-periodicity
  `H_per L (fun m ↦ x m + 1) = H_per L x`.
* `Papers.arxiv_1506_03582.coordPartialDeriv` / `coordSecondPartialDeriv`: first and second
  coordinate partial derivatives on `(Fin n → ℝ) → ℝ`, and their identification with
  `sitePartialDeriv` and `siteSecondPartialDeriv`.
* `Papers.arxiv_1506_03582.hullConfig1D` / `hullShift`: hull configuration
  `u_k^β = ω k + β + h(ω k + β)`.
* `Papers.arxiv_1506_03582.strictMono_add_of_abs_deriv_lt_one`: sufficient derivative bound
  `|deriv h t| ≤ c < 1` ensuring strict monotonicity of `t ↦ t + h t`.
* `Papers.arxiv_1506_03582.hullEulerLagrangeOp`: continuous 1D hull Euler–Lagrange operator and
  equilibrium-shift theorem showing that a continuous hull solution generates a foliation of
  equilibria.
* `Papers.arxiv_1506_03582.isGroundState_periodic1D` /
  `isGroundState_periodic1D_of_finiteRange`: Theorem 14 of `paper5.tex`, showing that every leaf of
  a ferromagnetic, uniformly strictly nearest-neighbor coupled, summable (or finite-range)
  diagonally `1`-periodic 1D model is a ground state.

## Source correspondence

* `paper5.tex`, lines 867–935 (Eq. (23), Eq. (24), hull invariance, Theorem 14).
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set MeasureTheory

/-! ### 1D Translation-Invariant Interaction Potentials -/

section Periodic1DPotential

/-- Embeds a 1D translation-invariant interaction family `H_per` into `InteractionPotential ℤ` by
evaluating `H_per L` on contiguous intervals `Finset.Icc k (k + L)` and setting `0` elsewhere. -/
def periodic1DPotential (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) :
    InteractionPotential ℤ :=
  fun B w ↦
    if hB : B.Nonempty then
      if hIcc : B = Finset.Icc (B.min' hB) (B.max' hB) then
        H_per (B.max' hB - B.min' hB).toNat
          (fun m ↦ w ⟨B.min' hB + (m.1 : ℤ), by
            have := Finset.min'_le B (B.max' hB) (Finset.max'_mem B hB)
            exact (Finset.ext_iff.mp hIcc _).mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)
      else 0
    else 0

/-- Unfolding definition of `periodic1DPotential`. -/
theorem periodic1DPotential_def (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (B : Finset ℤ) (w : B → ℝ) :
    periodic1DPotential H_per B w =
      if hB : B.Nonempty then
        if hIcc : B = Finset.Icc (B.min' hB) (B.max' hB) then
          H_per (B.max' hB - B.min' hB).toNat
            (fun m ↦ w ⟨B.min' hB + (m.1 : ℤ), by
              have := Finset.min'_le B (B.max' hB) (Finset.max'_mem B hB)
              exact (Finset.ext_iff.mp hIcc _).mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)
        else 0
      else 0 := by
  rfl

private theorem H_per_cast_congr (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    {L₁ L₂ : ℕ} (hL : L₁ = L₂) (x₁ : Fin (L₁ + 1) → ℝ) (x₂ : Fin (L₂ + 1) → ℝ)
    (hx : ∀ m : Fin (L₁ + 1), x₁ m = x₂ ⟨m.1, hL ▸ m.isLt⟩) :
    H_per L₁ x₁ = H_per L₂ x₂ := by
  subst hL; congr 1; ext m; exact hx m

private theorem Icc_int_nat_min' (k : ℤ) (L : ℕ)
    (hB : (Finset.Icc k (k + (L : ℤ))).Nonempty) :
    (Finset.Icc k (k + (L : ℤ))).min' hB = k :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    (Finset.le_min' _ hB k fun _ hx ↦ (Finset.mem_Icc.mp hx).1)

private theorem Icc_int_nat_max' (k : ℤ) (L : ℕ)
    (hB : (Finset.Icc k (k + (L : ℤ))).Nonempty) :
    (Finset.Icc k (k + (L : ℤ))).max' hB = k + (L : ℤ) :=
  le_antisymm (Finset.max'_le _ hB (k + (L : ℤ)) fun _ hx ↦ (Finset.mem_Icc.mp hx).2)
    (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

/-- Evaluation of `periodic1DPotential H_per` on a contiguous integer interval `[k, k + L]`. -/
@[simp]
theorem periodic1DPotential_Icc (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (k : ℤ) (L : ℕ) (w : (Finset.Icc k (k + (L : ℤ))) → ℝ) :
    periodic1DPotential H_per (Finset.Icc k (k + (L : ℤ))) w =
      H_per L (fun m : Fin (L + 1) ↦
        w ⟨k + (m.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) := by
  have hB : (Finset.Icc k (k + (L : ℤ))).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hmin := Icc_int_nat_min' k L hB
  have hmax := Icc_int_nat_max' k L hB
  have hIcc : Finset.Icc k (k + (L : ℤ)) =
      Finset.Icc ((Finset.Icc k (k + (L : ℤ))).min' hB)
        ((Finset.Icc k (k + (L : ℤ))).max' hB) := by rw [hmin, hmax]
  rw [periodic1DPotential_def, dite_eq_left_of_eq_true (eq_true hB),
    dite_eq_left_of_eq_true (eq_true hIcc)]
  have hL : ((Finset.Icc k (k + (L : ℤ))).max' hB -
      (Finset.Icc k (k + (L : ℤ))).min' hB).toNat = L := by rw [hmin, hmax]; omega
  refine H_per_cast_congr H_per hL _ _ fun m ↦ ?_
  congr 1; ext; simp [hmin]

/-- Clusters not equal to any contiguous integer interval `[k, k + L]` have zero potential. -/
theorem periodic1DPotential_eq_zero_of_not_Icc
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) {B : Finset ℤ}
    (hnot : ∀ (k : ℤ) (L : ℕ), B ≠ Finset.Icc k (k + (L : ℤ))) :
    periodic1DPotential H_per B = 0 := by
  ext w; rw [periodic1DPotential_def]
  split_ifs with hB hIcc
  · exfalso
    have hle := Finset.min'_le B (B.max' hB) (Finset.max'_mem B hB)
    exact hnot (B.min' hB) (B.max' hB - B.min' hB).toNat (by convert hIcc using 2; omega)
  · rfl
  · rfl

/-- Uniqueness of `(k, L)` representing a contiguous integer interval `Finset.Icc k (k + L)`. -/
theorem Icc_int_nat_inj {k₁ k₂ : ℤ} {L₁ L₂ : ℕ}
    (h : Finset.Icc k₁ (k₁ + (L₁ : ℤ)) = Finset.Icc k₂ (k₂ + (L₂ : ℤ))) :
    k₁ = k₂ ∧ L₁ = L₂ := by
  have hB₁ : (Finset.Icc k₁ (k₁ + (L₁ : ℤ))).Nonempty :=
    ⟨k₁, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hB₂ : (Finset.Icc k₂ (k₂ + (L₂ : ℤ))).Nonempty :=
    ⟨k₂, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hmin : k₁ = k₂ := by
    rw [← Icc_int_nat_min' k₁ L₁ hB₁, ← Icc_int_nat_min' k₂ L₂ hB₂]; simp_rw [h]
  have hmax : k₁ + (L₁ : ℤ) = k₂ + (L₂ : ℤ) := by
    rw [← Icc_int_nat_max' k₁ L₁ hB₁, ← Icc_int_nat_max' k₂ L₂ hB₂]; simp_rw [h]
  exact ⟨hmin, by omega⟩

/-- Metric diameter of a set interval `Set.Icc k (k + L)` in `ℤ` is `L`. -/
private theorem diam_Icc_int_nat_set (k : ℤ) (L : ℕ) :
    Metric.diam (Set.Icc k (k + (L : ℤ))) = (L : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [Set.mem_Icc] at hx hy; rw [Int.dist_eq, abs_sub_le_iff]
    exact ⟨by exact_mod_cast (by omega : x - y ≤ (L : ℤ)),
      by exact_mod_cast (by omega : y - x ≤ (L : ℤ))⟩
  · have hmem1 : k ∈ Set.Icc k (k + (L : ℤ)) := Set.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hmem2 : k + (L : ℤ) ∈ Set.Icc k (k + (L : ℤ)) := Set.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hbd : Bornology.IsBounded (Set.Icc k (k + (L : ℤ))) := by
      rw [← Finset.coe_Icc]; exact (Finset.Icc k (k + (L : ℤ))).finite_toSet.isBounded
    have hdist := Metric.dist_le_diam_of_mem hbd hmem1 hmem2
    rw [Int.dist_eq] at hdist
    have heq : |(k : ℝ) - ((k + (L : ℤ) : ℤ) : ℝ)| = (L : ℝ) := by
      push_cast; rw [show (k : ℝ) - ((k : ℝ) + (L : ℝ)) = -(L : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg L)]
    linarith

/-- Metric diameter of a finset interval `Finset.Icc k (k + L)` in `ℤ` is `L`. -/
private theorem diam_Icc_int_nat (k : ℤ) (L : ℕ) :
    Metric.diam ((Finset.Icc k (k + (L : ℤ)) : Finset ℤ) : Set ℤ) = (L : ℝ) := by
  rw [Finset.coe_Icc, diam_Icc_int_nat_set]

/-- Diagonal `1`-periodicity of a 1D interaction family `H_per`. -/
def IsDiagonallyPeriodic1D (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) : Prop :=
  ∀ (L : ℕ) (x : Fin (L + 1) → ℝ), H_per L (fun m ↦ x m + 1) = H_per L x

@[simp]
theorem isDiagonallyPeriodic1D_iff {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} :
    IsDiagonallyPeriodic1D H_per ↔
      ∀ (L : ℕ) (x : Fin (L + 1) → ℝ), H_per L (fun m ↦ x m + 1) = H_per L x :=
  Iff.rfl

private theorem shift_nat_of_isDiagonallyPeriodic1D
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hPer : IsDiagonallyPeriodic1D H_per) (L : ℕ) (x : Fin (L + 1) → ℝ) (n : ℕ) :
    H_per L (fun m ↦ x m + (n : ℝ)) = H_per L x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (fun m ↦ x m + ((n + 1 : ℕ) : ℝ)) = fun m ↦ (x m + (n : ℝ)) + 1 := by
      ext m; push_cast; ring
    rw [hstep, isDiagonallyPeriodic1D_iff.mp hPer, ih]

/-- Diagonally `1`-periodic potentials are invariant under arbitrary integer diagonal shifts. -/
theorem IsDiagonallyPeriodic1D.shift_int {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hPer : IsDiagonallyPeriodic1D H_per) (L : ℕ) (x : Fin (L + 1) → ℝ) (n : ℤ) :
    H_per L (fun m ↦ x m + (n : ℝ)) = H_per L x := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact shift_nat_of_isDiagonallyPeriodic1D hPer L x k
  · let y : Fin (L + 1) → ℝ := fun m ↦ x m - (k : ℝ)
    have hshift : (fun m ↦ y m + (k : ℝ)) = x := by ext m; dsimp [y]; ring
    have hy : (fun m ↦ x m + ((-(k : ℤ) : ℤ) : ℝ)) = y := by
      ext m; dsimp [y]; push_cast; ring
    rw [hy, ← shift_nat_of_isDiagonallyPeriodic1D hPer L y k, hshift]

/-! ### Coordinate Partial Derivatives and Lattice Identification -/

/-- First coordinate partial derivative `∂_i F(x)` on `Fin n → ℝ`. -/
noncomputable def coordPartialDeriv {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ F (x + t • Pi.single i (1 : ℝ))) 0

theorem coordPartialDeriv_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordPartialDeriv F i x =
      deriv (fun t : ℝ ↦ F (x + t • Pi.single i (1 : ℝ))) 0 := by rfl

/-- Second coordinate partial derivative `∂_j ∂_i F(x)` on `Fin n → ℝ`. -/
noncomputable def coordSecondPartialDeriv {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ coordPartialDeriv F i (x + s • Pi.single j (1 : ℝ))) 0

theorem coordSecondPartialDeriv_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (i j : Fin n)
    (x : Fin n → ℝ) :
    coordSecondPartialDeriv F i j x =
      deriv (fun s : ℝ ↦ coordPartialDeriv F i (x + s • Pi.single j (1 : ℝ))) 0 := by rfl

@[simp]
theorem coordPartialDeriv_zero {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    coordPartialDeriv (0 : (Fin n → ℝ) → ℝ) i x = 0 := by simp [coordPartialDeriv_def]

@[simp]
theorem coordSecondPartialDeriv_zero {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    coordSecondPartialDeriv (0 : (Fin n → ℝ) → ℝ) i j x = 0 := by
  simp [coordSecondPartialDeriv_def]

private theorem hasDerivAt_comp_affine_fin {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {F' : (Fin n → ℝ) →L[ℝ] ℝ} (x₀ v : Fin n → ℝ) (t : ℝ)
    (hF : HasFDerivAt F F' (x₀ + t • v)) :
    HasDerivAt (fun s : ℝ ↦ F (x₀ + s • v)) (F' v) t := by
  let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have haff : HasFDerivAt (fun s : ℝ ↦ x₀ + L s) L t := by simpa using L.hasFDerivAt.const_add x₀
  have hF' : HasFDerivAt F F' (x₀ + L t) := by simpa [L] using hF
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (x₀ + L s)) ((F'.comp L) 1) t :=
    (hF'.comp t haff).hasDerivAt
  simpa [L] using hcomp

/-- First coordinate derivative equals the Fréchet derivative along `Pi.single i 1`. -/
theorem coordPartialDeriv_eq_fderiv {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hDiff : Differentiable ℝ F) (i : Fin n) (x : Fin n → ℝ) :
    coordPartialDeriv F i x = fderiv ℝ F x (Pi.single i 1) := by
  rw [coordPartialDeriv_def]
  have hF : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using (hDiff x).hasFDerivAt
  exact (hasDerivAt_comp_affine_fin x (Pi.single i 1) 0 hF).deriv

/-- Second coordinate derivative equals the second Fréchet derivative along `(j, i)`. -/
theorem coordSecondPartialDeriv_eq_fderiv2 {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hC2 : ContDiff ℝ 2 F) (i j : Fin n) (x : Fin n → ℝ) :
    coordSecondPartialDeriv F i j x =
      fderiv ℝ (fderiv ℝ F) x (Pi.single j 1) (Pi.single i 1) := by
  have hC1 : ContDiff ℝ 1 (fderiv ℝ F) := ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2
  have hDiff1 : Differentiable ℝ F := hC2.differentiable (by decide)
  have hDiff2 : Differentiable ℝ (fderiv ℝ F) := hC1.differentiable one_ne_zero
  let evalI : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  have hF : HasFDerivAt (fun y : Fin n → ℝ ↦ evalI (fderiv ℝ F y))
      (evalI.comp (fderiv ℝ (fderiv ℝ F) x)) (x + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
    have h0 : x + (0 : ℝ) • Pi.single j (1 : ℝ) = x := by simp
    rw [h0]; exact evalI.hasFDerivAt.comp x (hDiff2 x).hasFDerivAt
  have hcomp := hasDerivAt_comp_affine_fin x (Pi.single j 1) 0 hF
  rw [coordSecondPartialDeriv_def]
  have heq : (fun s : ℝ ↦ coordPartialDeriv F i (x + s • Pi.single j (1 : ℝ))) =
      fun s : ℝ ↦ evalI (fderiv ℝ F (x + s • Pi.single j (1 : ℝ))) := by
    ext s; rw [coordPartialDeriv_eq_fderiv hDiff1]; rfl
  rw [heq, hcomp.deriv]; rfl

/-- Symmetry of mixed second coordinate partial derivatives for `C²` functions. -/
theorem coordSecondPartialDeriv_comm {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hC2 : ContDiff ℝ 2 F) (i j : Fin n) (x : Fin n → ℝ) :
    coordSecondPartialDeriv F i j x = coordSecondPartialDeriv F j i x := by
  rw [coordSecondPartialDeriv_eq_fderiv2 hC2, coordSecondPartialDeriv_eq_fderiv2 hC2]
  exact ((hC2.contDiffAt).isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (Pi.single i 1)

/-- Diagonal `1`-periodicity of `coordPartialDeriv (H_per L)` under integer shifts. -/
theorem IsDiagonallyPeriodic1D.coordPartialDeriv_shift_int
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hPer : IsDiagonallyPeriodic1D H_per) (L : ℕ) (i : Fin (L + 1))
    (x : Fin (L + 1) → ℝ) (n : ℤ) :
    coordPartialDeriv (H_per L) i (fun m ↦ x m + (n : ℝ)) =
      coordPartialDeriv (H_per L) i x := by
  rw [coordPartialDeriv_def, coordPartialDeriv_def]
  congr 1; ext t
  have hadd : (fun m ↦ x m + (n : ℝ)) + t • Pi.single i (1 : ℝ) =
      fun m ↦ ((x + t • Pi.single i (1 : ℝ)) : Fin (L + 1) → ℝ) m + (n : ℝ) := by
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hadd, hPer.shift_int]

/-- Diagonal `1`-periodicity of `coordSecondPartialDeriv (H_per L)` under integer shifts. -/
theorem IsDiagonallyPeriodic1D.coordSecondPartialDeriv_shift_int
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hPer : IsDiagonallyPeriodic1D H_per) (L : ℕ) (i j : Fin (L + 1))
    (x : Fin (L + 1) → ℝ) (n : ℤ) :
    coordSecondPartialDeriv (H_per L) i j (fun m ↦ x m + (n : ℝ)) =
      coordSecondPartialDeriv (H_per L) i j x := by
  rw [coordSecondPartialDeriv_def, coordSecondPartialDeriv_def]
  congr 1; ext s
  have hadd : (fun m ↦ x m + (n : ℝ)) + s • Pi.single j (1 : ℝ) =
      fun m ↦ ((x + s • Pi.single j (1 : ℝ)) : Fin (L + 1) → ℝ) m + (n : ℝ) := by
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hadd, hPer.coordPartialDeriv_shift_int]

/-- Identification of `sitePartialDeriv` on `[k, k + L]` with `coordPartialDeriv`. -/
theorem sitePartialDeriv_periodic1DPotential_Icc
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (k : ℤ) (L : ℕ) (j : Fin (L + 1)) (u : ℤ → ℝ) :
    sitePartialDeriv (periodic1DPotential H_per) (Finset.Icc k (k + (L : ℤ)))
        (k + (j.1 : ℤ)) u =
      coordPartialDeriv (H_per L) j (fun m : Fin (L + 1) ↦ u (k + (m.1 : ℤ))) := by
  rw [sitePartialDeriv_def, coordPartialDeriv_def]; congr 1; ext t
  rw [periodic1DPotential_Icc]; congr 1; ext m
  by_cases hm : m = j
  · subst hm; simp [Finset.restrict]
  · have hne : k + (m.1 : ℤ) ≠ k + (j.1 : ℤ) := fun h ↦ hm (Fin.ext (by omega))
    simp [Finset.restrict, kroneckerDelta_of_ne hne, Pi.single_eq_of_ne hm]

/-- Identification of `siteSecondPartialDeriv` on `[k, k + L]` with `coordSecondPartialDeriv`. -/
theorem siteSecondPartialDeriv_periodic1DPotential_Icc
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (k : ℤ) (L : ℕ) (i j : Fin (L + 1)) (u : ℤ → ℝ) :
    siteSecondPartialDeriv (periodic1DPotential H_per) (Finset.Icc k (k + (L : ℤ)))
        (k + (i.1 : ℤ)) (k + (j.1 : ℤ)) u =
      coordSecondPartialDeriv (H_per L) i j
        (fun m : Fin (L + 1) ↦ u (k + (m.1 : ℤ))) := by
  rw [siteSecondPartialDeriv_def, coordSecondPartialDeriv_def]; congr 1; ext s
  rw [sitePartialDeriv_periodic1DPotential_Icc]; congr 1; ext m
  by_cases hm : m = j
  · subst hm; simp
  · have hne : k + (m.1 : ℤ) ≠ k + (j.1 : ℤ) := fun h ↦ hm (Fin.ext (by omega))
    simp [kroneckerDelta_of_ne hne, Pi.single_eq_of_ne hm]

/-- `C²` regularity lifts from `H_per` to `periodic1DPotential H_per`. -/
theorem contDiff_periodic1DPotential {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hC2 : ∀ L : ℕ, ContDiff ℝ 2 (H_per L)) (B : Finset ℤ) :
    ContDiff ℝ 2 (periodic1DPotential H_per B) := by
  by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
  · obtain ⟨k, L, rfl⟩ := hIcc
    let evalCLM : (Finset.Icc k (k + (L : ℤ)) → ℝ) →L[ℝ] (Fin (L + 1) → ℝ) :=
      ContinuousLinearMap.pi fun m : Fin (L + 1) ↦
        ContinuousLinearMap.proj (R := ℝ)
          (⟨k + (m.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ :
            Finset.Icc k (k + (L : ℤ)))
    have heq : periodic1DPotential H_per (Finset.Icc k (k + (L : ℤ))) = H_per L ∘ evalCLM := by
      ext w; rw [periodic1DPotential_Icc]; rfl
    rw [heq]; exact (hC2 L).comp evalCLM.contDiff
  · push Not at hIcc; rw [periodic1DPotential_eq_zero_of_not_Icc H_per hIcc]; exact contDiff_const

/-- `IsFerromagnetic` for `periodic1DPotential H_per` from `C²` and off-diagonal concavity. -/
theorem isFerromagnetic_periodic1DPotential {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hC2 : ∀ L : ℕ, ContDiff ℝ 2 (H_per L))
    (hFerro : ∀ (L : ℕ) (i j : Fin (L + 1)) (x : Fin (L + 1) → ℝ),
      i ≠ j → coordSecondPartialDeriv (H_per L) i j x ≤ 0) :
    IsFerromagnetic (periodic1DPotential H_per) := by
  refine ⟨contDiff_periodic1DPotential hC2, fun B p q u hpq ↦ ?_⟩
  by_cases hpB : p ∈ B
  · by_cases hqB : q ∈ B
    · by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
      · obtain ⟨k, L, rfl⟩ := hIcc; rw [Finset.mem_Icc] at hpB hqB
        let i : Fin (L + 1) := ⟨(p - k).toNat, by omega⟩
        let j : Fin (L + 1) := ⟨(q - k).toNat, by omega⟩
        have hp_eq : p = k + (i.1 : ℤ) := by dsimp [i]; omega
        have hq_eq : q = k + (j.1 : ℤ) := by dsimp [j]; omega
        rw [hp_eq, hq_eq, siteSecondPartialDeriv_periodic1DPotential_Icc]
        exact hFerro L i j _ fun h ↦ hpq (by rw [hp_eq, hq_eq, h])
      · push Not at hIcc
        rw [siteSecondPartialDeriv_eq_zero_of_cluster_zero
          (periodic1DPotential_eq_zero_of_not_Icc H_per hIcc)]
    · rw [siteSecondPartialDeriv_eq_zero_of_notMem_right _ p hqB]
  · rw [siteSecondPartialDeriv_eq_zero_of_notMem_left _ hpB]

/-- Uniformly strict nearest-neighbor coupling `∂_0 ∂_1 H_1 ≤ -η < 0` yields ferromagnetic
transitivity on `ℤ` along nearest-neighbor intervals `{k, k + 1}`. -/
theorem isFerromagneticTransitive_periodic1DPotential
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} (hC2_1 : ContDiff ℝ 2 (H_per 1))
    (hNN : ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 2 → ℝ, coordSecondPartialDeriv (H_per 1) 0 1 x ≤ -η)
    (u : ℝ → ℤ → ℝ) :
    IsFerromagneticTransitive (periodic1DPotential H_per) u := by
  obtain ⟨η, hη, hbound⟩ := hNN
  have h10 : ∀ x : Fin 2 → ℝ, coordSecondPartialDeriv (H_per 1) 1 0 x ≤ -η := fun x ↦ by
    rw [coordSecondPartialDeriv_comm hC2_1 1 0 x]; exact hbound x
  have hstep_up : ∀ (k : ℤ) (w : ℤ → ℝ),
      siteSecondPartialDeriv (periodic1DPotential H_per) (Finset.Icc k (k + 1)) k (k + 1) w <
        0 := fun k w ↦ by
    have h := siteSecondPartialDeriv_periodic1DPotential_Icc H_per k 1 0 1 w
    simp only [Nat.cast_one, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one] at h
    rw [h]; exact lt_of_le_of_lt (hbound _) (neg_lt_zero.mpr hη)
  have hstep_dn : ∀ (k : ℤ) (w : ℤ → ℝ),
      siteSecondPartialDeriv (periodic1DPotential H_per) (Finset.Icc k (k + 1)) (k + 1) k w <
        0 := fun k w ↦ by
    have h := siteSecondPartialDeriv_periodic1DPotential_Icc H_per k 1 1 0 w
    simp only [Nat.cast_one, Fin.val_one, Fin.val_zero, Nat.cast_zero, add_zero] at h
    rw [h]; exact lt_of_le_of_lt (h10 _) (neg_lt_zero.mpr hη)
  rw [isFerromagneticTransitive_iff]; intro p q
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · refine ⟨(q - p).toNat, by omega, fun m ↦ p + (m.1 : ℤ),
      fun m ↦ Finset.Icc (p + (m.1 : ℤ)) (p + (m.1 : ℤ) + 1), by simp, ?_, fun m ↦ ?_⟩
    · simp only [Fin.val_last]; omega
    · refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; omega,
        Finset.mem_Icc.mpr ⟨by simp only [Fin.val_castSucc]; omega,
          by simp only [Fin.val_castSucc]; omega⟩,
        Finset.mem_Icc.mpr ⟨by simp only [Fin.val_succ]; push_cast; omega,
          by simp only [Fin.val_succ]; push_cast; omega⟩, fun β φ _ ↦ ?_⟩
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [show p + ((m.1 + 1 : ℕ) : ℤ) = (p + (m.1 : ℤ)) + 1 by push_cast; ring]
      exact hstep_up (p + (m.1 : ℤ)) (u β + φ)
  · refine ⟨2, by decide, ![p, p + 1, p], ![Finset.Icc p (p + 1), Finset.Icc p (p + 1)],
      rfl, rfl, fun m ↦ ?_⟩
    fin_cases m <;> dsimp
    · exact ⟨by omega, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun β φ _ ↦ hstep_up p (u β + φ)⟩
    · exact ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, fun β φ _ ↦ hstep_dn p (u β + φ)⟩
  · refine ⟨(p - q).toNat, by omega, fun m ↦ p - (m.1 : ℤ),
      fun m ↦ Finset.Icc (p - (m.1 : ℤ) - 1) (p - (m.1 : ℤ)), by simp, ?_, fun m ↦ ?_⟩
    · simp only [Fin.val_last]; omega
    · refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; omega,
        Finset.mem_Icc.mpr ⟨by simp only [Fin.val_castSucc]; omega,
          by simp only [Fin.val_castSucc]; omega⟩,
        Finset.mem_Icc.mpr ⟨by simp only [Fin.val_succ]; push_cast; omega,
          by simp only [Fin.val_succ]; push_cast; omega⟩, fun β φ _ ↦ ?_⟩
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hIcc : Finset.Icc (p - (m.1 : ℤ) - 1) (p - (m.1 : ℤ)) =
          Finset.Icc (p - (m.1 : ℤ) - 1) ((p - (m.1 : ℤ) - 1) + 1) := by congr 1; omega
      have h1 : p - ((m.1 + 1 : ℕ) : ℤ) = p - (m.1 : ℤ) - 1 := by push_cast; ring
      rw [h1, hIcc]
      convert hstep_dn (p - (m.1 : ℤ) - 1) (u β + φ) using 2
      omega

end Periodic1DPotential

/-! ### Hull Functions, Foliations, and Hull Equilibrium Shift -/

section HullFunctions

/-- Shifted hull function `h^β(θ) = β + h(θ + β)`. -/
def hullShift (h : ℝ → ℝ) (β θ : ℝ) : ℝ := β + h (θ + β)

theorem hullShift_def (h : ℝ → ℝ) (β : ℝ) :
    hullShift h β = fun θ : ℝ ↦ β + h (θ + β) := by rfl

@[simp]
theorem hullShift_apply (h : ℝ → ℝ) (β θ : ℝ) :
    hullShift h β θ = β + h (θ + β) := by rfl

/-- Hull-parameterized configuration family `u_k^β = ω * k + β + h(ω * k + β)` on `ℤ`. -/
def hullConfig1D (ω : ℝ) (h : ℝ → ℝ) (β : ℝ) (k : ℤ) : ℝ :=
  ω * (k : ℝ) + β + h (ω * (k : ℝ) + β)

theorem hullConfig1D_def (ω : ℝ) (h : ℝ → ℝ) :
    hullConfig1D ω h = fun (β : ℝ) (k : ℤ) ↦ ω * (k : ℝ) + β + h (ω * (k : ℝ) + β) := by rfl

@[simp]
theorem hullConfig1D_apply (ω : ℝ) (h : ℝ → ℝ) (β : ℝ) (k : ℤ) :
    hullConfig1D ω h β k = ω * (k : ℝ) + β + h (ω * (k : ℝ) + β) := by rfl

/-- Decomposition `u_k^β = ω k + h^β(ω k)`. -/
theorem hullConfig1D_eq_add_hullShift (ω : ℝ) (h : ℝ → ℝ) (β : ℝ) (k : ℤ) :
    hullConfig1D ω h β k = ω * (k : ℝ) + hullShift h β (ω * (k : ℝ)) := by
  simp only [hullConfig1D_apply, hullShift_apply]; ring

/-- Any continuous `1`-periodic function `h : ℝ → ℝ` is globally bounded. -/
theorem periodic_bounded_of_continuous {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |h t| ≤ M := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Nonempty (Set.Icc (0 : ℝ) 1))
    (continuous_abs.comp hh_cont).continuousOn
  refine ⟨|h t₀|, abs_nonneg _, fun t ↦ ?_⟩
  have hper : h t = h (Int.fract t) := by rw [Int.fract, ← hh_per.sub_int_mul_eq ⌊t⌋, mul_one]
  rw [hper]; exact ht₀ ⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩

/-- Differences between any two leaves `hullConfig1D ω h β₁` and `hullConfig1D ω h β₂` are
uniformly bounded on `ℤ`. -/
theorem hullConfig1D_sub_bounded (ω : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h 1) (β₁ β₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, |hullConfig1D ω h β₁ k - hullConfig1D ω h β₂ k| ≤ C := by
  obtain ⟨M, _, hbound⟩ := periodic_bounded_of_continuous hh_cont hh_per
  refine ⟨|β₁ - β₂| + 2 * M, by positivity, fun k ↦ ?_⟩
  rw [show hullConfig1D ω h β₁ k - hullConfig1D ω h β₂ k =
      (β₁ - β₂) + (h (ω * (k : ℝ) + β₁) - h (ω * (k : ℝ) + β₂)) by
    simp only [hullConfig1D_apply]; ring]
  have h1 := hbound (ω * (k : ℝ) + β₁)
  have h2 := hbound (ω * (k : ℝ) + β₂)
  exact (abs_add_le _ _).trans
    (by gcongr; exact (abs_sub_le _ 0 _).trans (by simpa using by linarith))

theorem hullConfig1D_mono (ω : ℝ) {h : ℝ → ℝ} (hh_mono : Monotone fun t : ℝ ↦ t + h t)
    (k : ℤ) : Monotone fun β : ℝ ↦ hullConfig1D ω h β k :=
  fun _ _ hβ ↦ hh_mono (by linarith)

theorem hullConfig1D_strictMono (ω : ℝ) {h : ℝ → ℝ}
    (hh_strict : StrictMono fun t : ℝ ↦ t + h t) (k : ℤ) :
    StrictMono fun β : ℝ ↦ hullConfig1D ω h β k :=
  fun _ _ hβ ↦ hh_strict (by linarith)

/-- If `h : ℝ → ℝ` is differentiable with `|deriv h t| ≤ c < 1` everywhere, then
`t ↦ t + h t` is strictly increasing. -/
theorem strictMono_add_of_abs_deriv_lt_one {h : ℝ → ℝ} (hh_diff : Differentiable ℝ h)
    {c : ℝ} (hc : c < 1) (hbound : ∀ t : ℝ, |deriv h t| ≤ c) :
    StrictMono fun t : ℝ ↦ t + h t := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hderiv : HasDerivAt (fun s : ℝ ↦ s + h s) (1 + deriv h t) t :=
    (hasDerivAt_id' t).add (hh_diff t).hasDerivAt
  rw [hderiv.deriv]
  linarith [(abs_le.mp (hbound t)).1]

theorem hullConfig1D_tendsto_atTop (ω : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h 1) (k : ℤ) :
    Tendsto (fun β : ℝ ↦ hullConfig1D ω h β k) atTop atTop := by
  obtain ⟨M, _, hbound⟩ := periodic_bounded_of_continuous hh_cont hh_per
  refine tendsto_atTop_mono (fun β ↦ ?_)
    ((tendsto_id : Tendsto id atTop atTop).atTop_add (tendsto_const_nhds (x := ω * (k : ℝ) - M)))
  simp only [hullConfig1D_apply, id_eq]
  linarith [(abs_le.mp (hbound (ω * (k : ℝ) + β))).1]

theorem hullConfig1D_tendsto_atBot (ω : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h 1) (k : ℤ) :
    Tendsto (fun β : ℝ ↦ hullConfig1D ω h β k) atBot atBot := by
  obtain ⟨M, _, hbound⟩ := periodic_bounded_of_continuous hh_cont hh_per
  refine tendsto_atBot_mono (fun β ↦ ?_)
    ((tendsto_id : Tendsto id atBot atBot).atBot_add (tendsto_const_nhds (x := ω * (k : ℝ) + M)))
  simp only [hullConfig1D_apply, id_eq]
  linarith [(abs_le.mp (hbound (ω * (k : ℝ) + β))).2]

theorem hullConfig1D_surjective (ω : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h 1) (k : ℤ) :
    Function.Surjective fun β : ℝ ↦ hullConfig1D ω h β k := by
  intro y
  have hcont : Continuous fun β : ℝ ↦ hullConfig1D ω h β k := by
    have heq : (fun β : ℝ ↦ hullConfig1D ω h β k) =
        fun β ↦ ω * (k : ℝ) + β + h (ω * (k : ℝ) + β) := by
      ext β; exact hullConfig1D_apply ω h β k
    rw [heq]
    exact (continuous_const.add continuous_id).add
      (hh_cont.comp (continuous_const.add continuous_id))
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp (hullConfig1D_tendsto_atBot ω hh_cont hh_per k) y).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp (hullConfig1D_tendsto_atTop ω hh_cont hh_per k) y).exists
  obtain ⟨β, _, hβ⟩ := intermediate_value_uIcc hcont.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩))
  exact ⟨β, hβ⟩

/-- Any continuous `1`-periodic hull function `h` with `Monotone (fun t ↦ t + h t)` whose leaves
are equilibria yields a foliation `IsFoliation (periodic1DPotential H_per) (hullConfig1D ω h)`. -/
theorem isFoliation_hullConfig1D (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) (ω : ℝ)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_per : Function.Periodic h 1)
    (hh_mono : Monotone fun t : ℝ ↦ t + h t)
    (hEq : ∀ β : ℝ, IsEquilibrium (periodic1DPotential H_per) (hullConfig1D ω h β)) :
    IsFoliation (periodic1DPotential H_per) (hullConfig1D ω h) where
  equilibrium := hEq
  mono := hullConfig1D_mono ω hh_mono
  tendsto_atTop := hullConfig1D_tendsto_atTop ω hh_cont hh_per
  tendsto_atBot := hullConfig1D_tendsto_atBot ω hh_cont hh_per
  surjective := hullConfig1D_surjective ω hh_cont hh_per

/-- Strict-foliation `(A2)'` version when `t ↦ t + h t` is strictly increasing. -/
theorem isStrictFoliation_hullConfig1D (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) (ω : ℝ)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_per : Function.Periodic h 1)
    (hh_strict : StrictMono fun t : ℝ ↦ t + h t)
    (hEq : ∀ β : ℝ, IsEquilibrium (periodic1DPotential H_per) (hullConfig1D ω h β)) :
    IsStrictFoliation (periodic1DPotential H_per) (hullConfig1D ω h) where
  toIsFoliation := isFoliation_hullConfig1D H_per ω hh_cont hh_per hh_strict.monotone hEq
  strictMono := hullConfig1D_strictMono ω hh_strict

/-- Cluster evaluation vector `(θ + ω(m - j)) + h(θ + ω(m - j))` in the continuous hull
Euler–Lagrange equation. -/
def hullClusterVec (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) (L : ℕ) (j : Fin (L + 1)) :
    Fin (L + 1) → ℝ :=
  fun m ↦ (θ + ω * ((m.1 : ℝ) - (j.1 : ℝ))) + h (θ + ω * ((m.1 : ℝ) - (j.1 : ℝ)))

@[simp]
theorem hullClusterVec_apply (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) (L : ℕ) (j m : Fin (L + 1)) :
    hullClusterVec ω h θ L j m =
      (θ + ω * ((m.1 : ℝ) - (j.1 : ℝ))) + h (θ + ω * ((m.1 : ℝ) - (j.1 : ℝ))) := by rfl

/-- Single `(L, j)` summand `∂_j H_L(hullClusterVec ω h θ L j)` in the continuous hull
operator. -/
noncomputable def hullEulerLagrangeTerm (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) (p : Σ L : ℕ, Fin (L + 1)) : ℝ :=
  coordPartialDeriv (H_per p.1) p.2 (hullClusterVec ω h θ p.1 p.2)

theorem hullEulerLagrangeTerm_def (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) (p : Σ L : ℕ, Fin (L + 1)) :
    hullEulerLagrangeTerm H_per ω h θ p =
      coordPartialDeriv (H_per p.1) p.2 (hullClusterVec ω h θ p.1 p.2) := by rfl

/-- Summability of the continuous 1D hull Euler–Lagrange series at phase `θ`. -/
def SummableHullEulerLagrange (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) : Prop :=
  Summable (hullEulerLagrangeTerm H_per ω h θ)

@[simp]
theorem summableHullEulerLagrange_iff (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) :
    SummableHullEulerLagrange H_per ω h θ ↔
      Summable (hullEulerLagrangeTerm H_per ω h θ) := Iff.rfl

/-- Continuous 1D hull Euler–Lagrange operator `E_hull(θ)`. -/
noncomputable def hullEulerLagrangeOp (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑' p : Σ L : ℕ, Fin (L + 1), hullEulerLagrangeTerm H_per ω h θ p

theorem hullEulerLagrangeOp_def (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ)
    (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) :
    hullEulerLagrangeOp H_per ω h θ =
      ∑' p : Σ L : ℕ, Fin (L + 1), hullEulerLagrangeTerm H_per ω h θ p := by rfl

private def clusterOfHullIdx (i : ℤ) (p : Σ L : ℕ, Fin (L + 1)) : Finset ℤ :=
  Finset.Icc (i - (p.2.1 : ℤ)) (i - (p.2.1 : ℤ) + (p.1 : ℤ))

private theorem clusterOfHullIdx_injective (i : ℤ) :
    Function.Injective (clusterOfHullIdx i) := by
  intro ⟨L₁, j₁⟩ ⟨L₂, j₂⟩ heq
  dsimp [clusterOfHullIdx] at heq
  obtain ⟨hk, hL⟩ := Icc_int_nat_inj heq
  subst hL
  have hfin : j₁ = j₂ := Fin.ext (by omega)
  subst hfin; rfl

private theorem sitePartialDeriv_clusterOfHullIdx_eq
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) (ω : ℝ) (h : ℝ → ℝ) (β : ℝ) (i : ℤ)
    (p : Σ L : ℕ, Fin (L + 1)) :
    sitePartialDeriv (periodic1DPotential H_per) (clusterOfHullIdx i p) i
        (hullConfig1D ω h β) =
      hullEulerLagrangeTerm H_per ω h (ω * (i : ℝ) + β) p := by
  rcases p with ⟨L, j⟩
  have hi_eq : i = (i - (j.1 : ℤ)) + (j.1 : ℤ) := by omega
  dsimp [clusterOfHullIdx]
  conv_lhs => arg 3; rw [hi_eq]
  rw [sitePartialDeriv_periodic1DPotential_Icc, hullEulerLagrangeTerm_def]
  congr 1; ext m
  simp only [hullConfig1D_apply, hullClusterVec_apply]
  rw [show ω * ((i - (j.1 : ℤ) + (m.1 : ℤ) : ℤ) : ℝ) + β =
      (ω * (i : ℝ) + β) + ω * ((m.1 : ℝ) - (j.1 : ℝ)) by push_cast; ring]

private theorem sitePartialDeriv_eq_zero_of_notMem_range_clusterOfHullIdx
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) (i : ℤ) (u : ℤ → ℝ)
    {B : Finset ℤ} (hB : B ∉ Set.range (clusterOfHullIdx i)) :
    sitePartialDeriv (periodic1DPotential H_per) B i u = 0 := by
  by_cases hiB : i ∈ B
  · by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
    · obtain ⟨k, L, rfl⟩ := hIcc; rw [Finset.mem_Icc] at hiB
      exfalso; apply hB
      refine ⟨⟨L, ⟨(i - k).toNat, by omega⟩⟩, ?_⟩
      dsimp [clusterOfHullIdx]; congr 1 <;> omega
    · push Not at hIcc
      exact sitePartialDeriv_eq_zero_of_cluster_zero
        (periodic1DPotential_eq_zero_of_not_Icc H_per hIcc) i u
  · exact sitePartialDeriv_eq_zero_of_notMem _ hiB u

/-- Equivalence between discrete Euler–Lagrange summability at site `i` on `hullConfig1D ω h β`
and continuous hull summability at `θ = ω i + β`. -/
theorem summableEulerLagrange_periodic1DPotential_hullConfig1D_iff
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) (ω : ℝ) (h : ℝ → ℝ) (β : ℝ) (i : ℤ) :
    SummableEulerLagrange (periodic1DPotential H_per) i (hullConfig1D ω h β) ↔
      SummableHullEulerLagrange H_per ω h (ω * (i : ℝ) + β) := by
  rw [summableEulerLagrange_iff, summableHullEulerLagrange_iff]
  have hterm : hullEulerLagrangeTerm H_per ω h (ω * (i : ℝ) + β) =
      (fun B ↦ sitePartialDeriv (periodic1DPotential H_per) B i (hullConfig1D ω h β)) ∘
        clusterOfHullIdx i := by
    ext p; exact (sitePartialDeriv_clusterOfHullIdx_eq H_per ω h β i p).symm
  rw [hterm]
  exact ((clusterOfHullIdx_injective i).summable_iff fun B hB ↦
    sitePartialDeriv_eq_zero_of_notMem_range_clusterOfHullIdx H_per i _ hB).symm

/-- Identity `E_i(u^β) = E_hull(ω i + β)`. -/
theorem eulerLagrangeOp_periodic1DPotential_hullConfig1D
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) (ω : ℝ) (h : ℝ → ℝ) (β : ℝ) (i : ℤ) :
    eulerLagrangeOp (periodic1DPotential H_per) i (hullConfig1D ω h β) =
      hullEulerLagrangeOp H_per ω h (ω * (i : ℝ) + β) := by
  rw [eulerLagrangeOp_def, hullEulerLagrangeOp_def]
  have hsub : Function.support
        (fun B ↦ sitePartialDeriv (periodic1DPotential H_per) B i (hullConfig1D ω h β)) ⊆
      Set.range (clusterOfHullIdx i) := fun B hB ↦ by
    by_contra hnot
    exact hB (sitePartialDeriv_eq_zero_of_notMem_range_clusterOfHullIdx H_per i _ hnot)
  rw [← (clusterOfHullIdx_injective i).tsum_eq hsub]
  exact tsum_congr fun p ↦ sitePartialDeriv_clusterOfHullIdx_eq H_per ω h β i p

/-- Periodicity of `hullEulerLagrangeTerm` under diagonal `1`-periodicity and `1`-periodic `h`. -/
theorem IsDiagonallyPeriodic1D.hullEulerLagrangeTerm_add_one
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} (hPer : IsDiagonallyPeriodic1D H_per)
    (ω : ℝ) {h : ℝ → ℝ} (hh_per : Function.Periodic h 1)
    (θ : ℝ) (p : Σ L : ℕ, Fin (L + 1)) :
    hullEulerLagrangeTerm H_per ω h (θ + 1) p = hullEulerLagrangeTerm H_per ω h θ p := by
  rw [hullEulerLagrangeTerm_def, hullEulerLagrangeTerm_def]
  have hvec : hullClusterVec ω h (θ + 1) p.1 p.2 =
      fun m ↦ hullClusterVec ω h θ p.1 p.2 m + (1 : ℤ) := by
    ext m; simp only [hullClusterVec_apply, Int.cast_one]
    rw [show θ + 1 + ω * ((m.1 : ℝ) - (p.2.1 : ℝ)) =
        (θ + ω * ((m.1 : ℝ) - (p.2.1 : ℝ))) + 1 by ring, hh_per]
    ring
  rw [hvec, hPer.coordPartialDeriv_shift_int]

theorem IsDiagonallyPeriodic1D.hullEulerLagrangeOp_periodic
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} (hPer : IsDiagonallyPeriodic1D H_per)
    (ω : ℝ) {h : ℝ → ℝ} (hh_per : Function.Periodic h 1) :
    Function.Periodic (hullEulerLagrangeOp H_per ω h) 1 := fun θ ↦ by
  rw [hullEulerLagrangeOp_def, hullEulerLagrangeOp_def]
  exact tsum_congr fun p ↦ hPer.hullEulerLagrangeTerm_add_one ω hh_per θ p

theorem IsDiagonallyPeriodic1D.summableHullEulerLagrange_periodic
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} (hPer : IsDiagonallyPeriodic1D H_per)
    (ω : ℝ) {h : ℝ → ℝ} (hh_per : Function.Periodic h 1) :
    Function.Periodic (SummableHullEulerLagrange H_per ω h) 1 := fun θ ↦ by
  apply propext; simp only [summableHullEulerLagrange_iff]
  rw [show hullEulerLagrangeTerm H_per ω h (θ + 1) = hullEulerLagrangeTerm H_per ω h θ from
    funext (hPer.hullEulerLagrangeTerm_add_one ω hh_per θ)]

/-- Equilibrium shift property (`paper5.tex`, lines 909–914): if `h` solves the continuous hull
equilibrium equation for all `θ : ℝ`, then `hullConfig1D ω h β` is an equilibrium for all `β`. -/
theorem isEquilibrium_hullConfig1D_of_hullEulerLagrange
    (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) (ω : ℝ) (h : ℝ → ℝ)
    (hHull : ∀ θ : ℝ, SummableHullEulerLagrange H_per ω h θ ∧
      hullEulerLagrangeOp H_per ω h θ = 0) (β : ℝ) :
    IsEquilibrium (periodic1DPotential H_per) (hullConfig1D ω h β) := by
  rw [isEquilibrium_iff]; intro i
  obtain ⟨hSum, hZero⟩ := hHull (ω * (i : ℝ) + β)
  exact ⟨(summableEulerLagrange_periodic1DPotential_hullConfig1D_iff H_per ω h β i).mpr hSum,
    by rw [eulerLagrangeOp_periodic1DPotential_hullConfig1D, hZero]⟩

/-- Periodic equilibrium shift on `[0, 1)`: solving on `[0, 1)` suffices under `1`-periodicity. -/
theorem isEquilibrium_hullConfig1D_of_hullEulerLagrange_Ico
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} (hPer : IsDiagonallyPeriodic1D H_per)
    (ω : ℝ) {h : ℝ → ℝ} (hh_per : Function.Periodic h 1)
    (hHull : ∀ θ ∈ Set.Ico (0 : ℝ) 1, SummableHullEulerLagrange H_per ω h θ ∧
      hullEulerLagrangeOp H_per ω h θ = 0) (β : ℝ) :
    IsEquilibrium (periodic1DPotential H_per) (hullConfig1D ω h β) := by
  refine isEquilibrium_hullConfig1D_of_hullEulerLagrange H_per ω h (fun θ ↦ ?_) β
  obtain ⟨hSum, hZero⟩ := hHull (Int.fract θ) ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩
  have hSum_per := (hPer.summableHullEulerLagrange_periodic ω hh_per).sub_int_mul_eq (x := θ) ⌊θ⌋
  have hOp_per := (hPer.hullEulerLagrangeOp_periodic ω hh_per).sub_int_mul_eq (x := θ) ⌊θ⌋
  rw [mul_one, ← Int.fract] at hSum_per hOp_per
  exact ⟨hSum_per ▸ hSum, hOp_per.symm ▸ hZero⟩

/-- For finite-range `H_per`, the continuous hull Euler–Lagrange series reduces to a finite
sum. -/
theorem hullEulerLagrangeOp_eq_sum_of_finiteRange
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} {L₀ : ℕ}
    (hRange : ∀ L ≥ L₀, H_per L = 0) (ω : ℝ) (h : ℝ → ℝ) (θ : ℝ) :
    SummableHullEulerLagrange H_per ω h θ ∧
      hullEulerLagrangeOp H_per ω h θ =
        ∑ L ∈ Finset.range L₀, ∑ j : Fin (L + 1),
          hullEulerLagrangeTerm H_per ω h θ ⟨L, j⟩ := by
  let F : Finset (Σ L : ℕ, Fin (L + 1)) := (Finset.range L₀).sigma fun _ ↦ Finset.univ
  have hvanish : ∀ p : (Σ L : ℕ, Fin (L + 1)), p ∉ F →
      hullEulerLagrangeTerm H_per ω h θ p = 0 := fun ⟨L, j⟩ hp ↦ by
    have hL : L₀ ≤ L := by
      by_contra hlt; push Not at hlt
      exact hp (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ j⟩)
    rw [hullEulerLagrangeTerm_def, hRange L hL, coordPartialDeriv_zero]
  refine ⟨summable_of_ne_finset_zero hvanish, ?_⟩
  rw [hullEulerLagrangeOp_def, tsum_eq_sum hvanish, Finset.sum_sigma]

end HullFunctions

/-! ### Summability and Theorem 14 (`paper5.tex`, lines 920–935) -/

section Theorem14

/-- Bounded-spread `C²` tail decay for a 1D translation-invariant interaction `H_per`. -/
def HasBoundedSpreadC2Decay (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    ∃ M : ℕ → ℝ,
      Summable (fun L : ℕ ↦ (L + 1 : ℝ) * M L) ∧
      ∀ (L : ℕ) (x : Fin (L + 1) → ℝ),
        (∀ m : Fin (L + 1), |x m - x 0| ≤ R * (L + 1 : ℝ)) →
        (∀ i : Fin (L + 1), |coordPartialDeriv (H_per L) i x| ≤ M L) ∧
        (∀ i j : Fin (L + 1), |coordSecondPartialDeriv (H_per L) i j x| ≤ M L)

@[simp]
theorem hasBoundedSpreadC2Decay_iff (H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ) :
    HasBoundedSpreadC2Decay H_per ↔
      ∀ R : ℝ, 0 ≤ R →
        ∃ M : ℕ → ℝ,
          Summable (fun L : ℕ ↦ (L + 1 : ℝ) * M L) ∧
          ∀ (L : ℕ) (x : Fin (L + 1) → ℝ),
            (∀ m : Fin (L + 1), |x m - x 0| ≤ R * (L + 1 : ℝ)) →
            (∀ i : Fin (L + 1), |coordPartialDeriv (H_per L) i x| ≤ M L) ∧
            (∀ i j : Fin (L + 1), |coordSecondPartialDeriv (H_per L) i j x| ≤ M L) :=
  Iff.rfl

/-- A uniform global `C²` bound with `∑ (L + 1)² M L < ∞` implies `HasBoundedSpreadC2Decay`. -/
theorem hasBoundedSpreadC2Decay_of_uniformC2
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hBound : ∃ M : ℕ → ℝ,
      Summable (fun L : ℕ ↦ ((L + 1 : ℝ) ^ 2) * M L) ∧
      ∀ (L : ℕ) (x : Fin (L + 1) → ℝ),
        (∀ i : Fin (L + 1), |coordPartialDeriv (H_per L) i x| ≤ M L) ∧
        (∀ i j : Fin (L + 1), |coordSecondPartialDeriv (H_per L) i j x| ≤ M L)) :
    HasBoundedSpreadC2Decay H_per := by
  obtain ⟨M, hSum, hM⟩ := hBound
  have hM0 : ∀ L : ℕ, 0 ≤ M L := fun L ↦ le_trans (abs_nonneg _) ((hM L 0).1 0)
  have hSum' : Summable (fun L : ℕ ↦ (L + 1 : ℝ) * M L) :=
    Summable.of_nonneg_of_le (fun L ↦ mul_nonneg (by positivity) (hM0 L)) (fun L ↦
      mul_le_mul_of_nonneg_right (by
        have hge : (1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast Nat.succ_pos L
        nlinarith) (hM0 L)) hSum
  exact fun _ _ ↦ ⟨M, hSum', fun L x _ ↦ hM L x⟩

private theorem uniform_tail_of_clusterOfHullIdx_bound (i : ℤ) (S : Set ℤ)
    (M : ℕ → ℝ) (hM0 : ∀ L : ℕ, 0 ≤ M L) (hSumM : Summable fun L : ℕ ↦ (L + 1 : ℝ) * M L)
    (F : ℝ → Finset ℤ → ℝ) (hF0 : ∀ t B, 0 ≤ F t B)
    (hF_out : ∀ t B, B ∉ Set.range (clusterOfHullIdx i) → F t B = 0)
    (hF_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Σ L : ℕ, Fin (L + 1),
      F t (clusterOfHullIdx i p) ≤ M p.1) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable fun B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} ↦ F t B.1) ∧
    TendstoUniformlyOn
      (fun (L₀ : ℝ) (t : ℝ) ↦
        ∑' B : {B : Finset ℤ // L₀ ≤ Metric.diam (B : Set ℤ) ∧ ((B : Set ℤ) ∩ S).Nonempty},
          F t B.1)
      (fun _ : ℝ ↦ (0 : ℝ)) atTop (Set.Icc (0 : ℝ) 1) := by
  classical
  let e := clusterOfHullIdx i
  have he_inj : Function.Injective e := clusterOfHullIdx_injective i
  have hfin_sum : ∀ L : ℕ, ∀ c : ℝ, Summable (fun _ : Fin (L + 1) ↦ c) := fun L _ ↦
    (hasSum_fintype _).summable
  have hSum_tail : ∀ N : ℕ,
      Summable (fun p : Σ L : ℕ, Fin (L + 1) ↦ if N ≤ p.1 then M p.1 else 0) := by
    intro N
    rw [summable_sigma_of_nonneg fun p ↦ by split_ifs <;> [exact hM0 p.1; exact le_rfl]]
    refine ⟨fun L ↦ hfin_sum L (if N ≤ L then M L else 0), ?_⟩
    have heq : (fun L : ℕ ↦ ∑' _ : Fin (L + 1), if N ≤ L then M L else 0) =
        fun L : ℕ ↦ if N ≤ L then (L + 1 : ℝ) * M L else 0 := by
      ext L; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs <;> simp
    rw [heq]
    exact hSumM.of_nonneg_of_le
      (fun L ↦ by split_ifs <;> [exact mul_nonneg (by positivity) (hM0 L); exact le_rfl])
      (fun L ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (hM0 L)])
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hS_e : Summable (fun p : Σ L : ℕ, Fin (L + 1) ↦ F t (e p)) :=
      (hSum_tail 0).of_nonneg_of_le (fun p ↦ hF0 t (e p)) fun p ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.zero_le p.1))]
        exact hF_le t ht p
    exact ((he_inj.summable_iff (hF_out t)).mp hS_e).subtype _
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hSumM.hasSum.tendsto_sum_nat ε hε
    have hTail_lt : (∑' p : Σ L : ℕ, Fin (L + 1), if N ≤ p.1 then M p.1 else 0) < ε := by
      rw [Summable.tsum_sigma' (fun L ↦ hfin_sum L (if N ≤ L then M L else 0)) (hSum_tail N)]
      have heq_sum : (∑' L : ℕ, ∑' _ : Fin (L + 1), if N ≤ L then M L else 0) =
          ∑' k : ℕ, ((k + N : ℕ) + 1 : ℝ) * M (k + N) := by
        have ht1 : (fun L : ℕ ↦ ∑' _ : Fin (L + 1), if N ≤ L then M L else 0) =
            fun L : ℕ ↦ if N ≤ L then (L + 1 : ℝ) * M L else 0 := by
          ext L; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; split_ifs <;> simp
        rw [ht1]
        have hc := (add_left_injective N).tsum_eq
          (f := fun L ↦ if N ≤ L then (L + 1 : ℝ) * M L else 0)
          (fun L hL ↦ by
            by_cases hNL : N ≤ L
            · exact ⟨L - N, Nat.sub_add_cancel hNL⟩
            · exact False.elim (by simp [hNL] at hL))
        rw [← hc]
        exact tsum_congr fun k ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.le_add_left N k))
      have hdist := hN N le_rfl; rw [Real.dist_eq, abs_sub_comm] at hdist
      have hsub := hSumM.sum_add_tsum_nat_add N
      have htnn : 0 ≤ ∑' k : ℕ, ((k + N : ℕ) + 1 : ℝ) * M (k + N) :=
        tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hM0 (k + N))
      dsimp only
      rw [heq_sum]
      rw [abs_of_nonneg (by linarith)] at hdist
      linarith
    filter_upwards [Filter.eventually_ge_atTop (N : ℝ)] with L₀ hL₀ t ht
    let s : Set (Finset ℤ) :=
      {B : Finset ℤ | L₀ ≤ Metric.diam (B : Set ℤ) ∧ ((B : Set ℤ) ∩ S).Nonempty}
    have hsupp : Function.support (s.indicator (F t)) ⊆ Set.range e := fun B hB ↦ by
      by_contra hnot; exact hB (by simp [Set.indicator_apply, hF_out t B hnot])
    have hle_e : ∀ p : Σ L : ℕ, Fin (L + 1),
        s.indicator (F t) (e p) ≤ if N ≤ p.1 then M p.1 else 0 := fun ⟨L, m⟩ ↦ by
      rw [Set.indicator_apply]; split_ifs with hs hNL
      · exact hF_le t ht ⟨L, m⟩
      · exfalso; apply hNL
        have hdiam : Metric.diam ((e ⟨L, m⟩ : Finset ℤ) : Set ℤ) = (L : ℝ) :=
          diam_Icc_int_nat _ L
        exact Nat.cast_le.mp (hL₀.trans (hdiam ▸ hs.1))
      · exact hM0 L
      · exact le_rfl
    have hsum_ind : Summable (fun p : Σ L : ℕ, Fin (L + 1) ↦ s.indicator (F t) (e p)) :=
      (hSum_tail N).of_nonneg_of_le
        (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ hF0 t _) _) hle_e
    have htsum_eq : (∑' B : {B : Finset ℤ //
          L₀ ≤ Metric.diam (B : Set ℤ) ∧ ((B : Set ℤ) ∩ S).Nonempty}, F t B.1) =
        ∑' p : Σ L : ℕ, Fin (L + 1), s.indicator (F t) (e p) := by
      change (∑' B : s, F t B.1) = _; rw [tsum_subtype s (F t), ← he_inj.tsum_eq hsupp]
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (tsum_nonneg fun _ ↦ hF0 t _), htsum_eq]
    exact lt_of_le_of_lt (hsum_ind.tsum_le_tsum hle_e (hSum_tail N)) hTail_lt

/-- Uniform segment tail decay for any globally bounded perturbation `φ` on `ℤ` along
`hullConfig1D` under `HasBoundedSpreadC2Decay`. -/
theorem hasUniformSegmentTailDecay_periodic1D_of_bounded
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hDecay : HasBoundedSpreadC2Decay H_per) (ω : ℝ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_per : Function.Periodic h 1)
    {φ : ℤ → ℝ} (hφ_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, |φ k| ≤ C) :
    HasUniformSegmentTailDecay (periodic1DPotential H_per) (hullConfig1D ω h) φ := by
  obtain ⟨M_h, _, hMh⟩ := periodic_bounded_of_continuous hh_cont hh_per
  obtain ⟨C, _, hC⟩ := hφ_bdd
  let R : ℝ := |ω| + 2 * M_h + 2 * C
  obtain ⟨M, hSumM, hMbound⟩ := hDecay R (by positivity)
  have hM0 : ∀ L : ℕ, 0 ≤ M L := fun L ↦
    le_trans (abs_nonneg _)
      ((hMbound L 0 (by intro m; simp only [Pi.zero_apply, sub_zero, abs_zero]; positivity)).1 0)
  have hpoint : ∀ (β t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ (k : ℤ) (L : ℕ),
      (∀ r : Fin (L + 1),
        |coordPartialDeriv (H_per L) r
          (fun m : Fin (L + 1) ↦ (hullConfig1D ω h β + t • φ) (k + (m.1 : ℤ)))| ≤ M L) ∧
      (∀ r s : Fin (L + 1),
        |coordSecondPartialDeriv (H_per L) r s
          (fun m : Fin (L + 1) ↦ (hullConfig1D ω h β + t • φ) (k + (m.1 : ℤ)))| ≤ M L) := by
    intro β t ht k L; refine hMbound L _ fun m ↦ ?_
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    have heq : (hullConfig1D ω h β + t • φ) (k + (m.1 : ℤ)) - (hullConfig1D ω h β + t • φ) k =
        ω * (m.1 : ℝ) + (h (ω * ((k : ℝ) + (m.1 : ℝ)) + β) - h (ω * (k : ℝ) + β)) +
          t * (φ (k + (m.1 : ℤ)) - φ k) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hullConfig1D_apply]; push_cast; ring
    rw [heq]
    have hm_le : (m.1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast le_of_lt m.isLt
    have hL_ge : (1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast Nat.succ_pos L
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have h1 : |ω * (m.1 : ℝ)| ≤ |ω| * (L + 1 : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
      rw [abs_mul, abs_of_nonneg hm_nn]
      exact mul_le_mul_of_nonneg_left hm_le (abs_nonneg ω)
    have h2 : |h (ω * ((k : ℝ) + (m.1 : ℝ)) + β) - h (ω * (k : ℝ) + β)| ≤ 2 * M_h :=
      (abs_sub_le _ 0 _).trans (by
        rw [sub_zero, zero_sub, abs_neg]
        linarith [hMh (ω * ((k : ℝ) + (m.1 : ℝ)) + β), hMh (ω * (k : ℝ) + β)])
    have h3 : |t * (φ (k + (m.1 : ℤ)) - φ k)| ≤ 2 * C := by
      rw [abs_mul]
      calc |t| * |φ (k + (m.1 : ℤ)) - φ k|
          ≤ 1 * (2 * C) := mul_le_mul ht_abs ((abs_sub_le _ 0 _).trans (by
              rw [sub_zero, zero_sub, abs_neg]; linarith [hC (k + (m.1 : ℤ)), hC k]))
              (abs_nonneg _) zero_le_one
        _ = 2 * C := one_mul _
    calc |ω * (m.1 : ℝ) + (h (ω * ((k : ℝ) + (m.1 : ℝ)) + β) - h (ω * (k : ℝ) + β)) +
            t * (φ (k + (m.1 : ℤ)) - φ k)|
        ≤ |ω * (m.1 : ℝ)| + |h (ω * ((k : ℝ) + (m.1 : ℝ)) + β) - h (ω * (k : ℝ) + β)| +
            |t * (φ (k + (m.1 : ℤ)) - φ k)| :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ |ω| * (L + 1 : ℝ) + (2 * M_h + 2 * C) := by linarith
      _ ≤ |ω| * (L + 1 : ℝ) + (2 * M_h + 2 * C) * (L + 1 : ℝ) := by
          gcongr; exact le_mul_of_one_le_right (by positivity) hL_ge
      _ = R * (L + 1 : ℝ) := by dsimp [R]; ring
  rw [hasUniformSegmentTailDecay_iff]; intro β i j
  have ht1 := uniform_tail_of_clusterOfHullIdx_bound i (Function.support φ) M hM0 hSumM
    (fun t B ↦ |sitePartialDeriv (periodic1DPotential H_per) B i (hullConfig1D ω h β + t • φ)|)
    (fun _ _ ↦ abs_nonneg _)
    (fun t B hB ↦ by
      rw [sitePartialDeriv_eq_zero_of_notMem_range_clusterOfHullIdx H_per i _ hB, abs_zero])
    (fun t ht ⟨L, m⟩ ↦ by
      have hi_eq : i = (i - (m.1 : ℤ)) + (m.1 : ℤ) := by omega
      dsimp [clusterOfHullIdx]; conv_lhs => arg 1; arg 3; rw [hi_eq]
      rw [sitePartialDeriv_periodic1DPotential_Icc]; exact (hpoint β t ht (i - (m.1 : ℤ)) L).1 m)
  have ht2 := uniform_tail_of_clusterOfHullIdx_bound i (Function.support φ) M hM0 hSumM
    (fun t B ↦ |siteSecondPartialDeriv (periodic1DPotential H_per) B i j
      (hullConfig1D ω h β + t • φ)|)
    (fun _ _ ↦ abs_nonneg _)
    (fun t B hB ↦ by
      by_cases hiB : i ∈ B
      · by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
        · obtain ⟨k, L, rfl⟩ := hIcc; rw [Finset.mem_Icc] at hiB
          exfalso; apply hB; refine ⟨⟨L, ⟨(i - k).toNat, by omega⟩⟩, ?_⟩
          dsimp [clusterOfHullIdx]; congr 1 <;> omega
        · push Not at hIcc
          rw [siteSecondPartialDeriv_eq_zero_of_cluster_zero
            (periodic1DPotential_eq_zero_of_not_Icc H_per hIcc), abs_zero]
      · rw [siteSecondPartialDeriv_eq_zero_of_notMem_left _ hiB, abs_zero])
    (fun t ht ⟨L, m⟩ ↦ by
      by_cases hjB : j ∈ clusterOfHullIdx i ⟨L, m⟩
      · dsimp [clusterOfHullIdx] at hjB
        have hjIcc := Finset.mem_Icc.mp hjB
        let n : Fin (L + 1) := ⟨(j - (i - (m.1 : ℤ))).toNat, by omega⟩
        have hi_eq : i = (i - (m.1 : ℤ)) + (m.1 : ℤ) := by omega
        have hj_eq : j = (i - (m.1 : ℤ)) + (n.1 : ℤ) := by dsimp [n]; omega
        dsimp [clusterOfHullIdx]
        conv_lhs => arg 1; arg 3; rw [hi_eq]
        conv_lhs => arg 1; arg 4; rw [hj_eq]
        rw [siteSecondPartialDeriv_periodic1DPotential_Icc]
        exact (hpoint β t ht (i - (m.1 : ℤ)) L).2 m n
      · rw [siteSecondPartialDeriv_eq_zero_of_notMem_right _ i hjB, abs_zero]; exact hM0 L)
  exact ⟨ht1.1, ht2.1, ht1.2, ht2.2⟩

/-- Full `IsSummableInteraction` for `periodic1DPotential H_per` and `hullConfig1D ω h` under
`HasBoundedSpreadC2Decay`, using boundedness of both finitely supported `φ` and leaf differences
`hullConfig1D ω h β₁ - hullConfig1D ω h β₂`. -/
theorem isSummableInteraction_periodic1D
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hDecay : HasBoundedSpreadC2Decay H_per) (ω : ℝ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_per : Function.Periodic h 1) :
    IsSummableInteraction (periodic1DPotential H_per) (hullConfig1D ω h) := by
  refine ⟨isCompactSupportSummable_iff.mpr fun φ hφ_fin ↦ ?_, fun β₁ β₂ ↦ ?_⟩
  · refine hasUniformSegmentTailDecay_periodic1D_of_bounded hDecay ω hh_cont hh_per ?_
    let S : Finset ℤ := hφ_fin.toFinset
    refine ⟨∑ k ∈ S, |φ k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun k ↦ ?_⟩
    by_cases hk : k ∈ S
    · exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (φ r)) hk
    · have hk0 : φ k = 0 := by by_contra hne; exact hk (hφ_fin.mem_toFinset.mpr hne)
      rw [hk0, abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · exact hasUniformSegmentTailDecay_periodic1D_of_bounded hDecay ω hh_cont hh_per
      (hullConfig1D_sub_bounded ω hh_cont hh_per β₁ β₂)

/-- Finite-range `H_per` gives `IsSummableInteraction (periodic1DPotential H_per) u`. -/
theorem isSummableInteraction_periodic1D_of_finiteRange
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} {L₀ : ℕ}
    (hRange : ∀ L ≥ L₀, H_per L = 0) (u : ℝ → ℤ → ℝ) :
    IsSummableInteraction (periodic1DPotential H_per) u := by
  refine isSummableInteraction_of_finiteRange hasFiniteMetricBalls_int u (L₀ := (L₀ : ℝ)) ?_
  rw [isFiniteRangeInteraction_iff]; intro B hdiam
  by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
  · obtain ⟨k, L, rfl⟩ := hIcc; rw [diam_Icc_int_nat] at hdiam
    ext w; simp [periodic1DPotential_Icc, hRange L (Nat.cast_le.mp hdiam)]
  · push Not at hIcc; exact periodic1DPotential_eq_zero_of_not_Icc H_per hIcc

/-- **Theorem 14** (`paper5.tex`, lines 920–935): every leaf `hullConfig1D ω h β` of a `C²`,
diagonally `1`-periodic, ferromagnetic, uniformly strictly nearest-neighbor coupled 1D model
satisfying `HasBoundedSpreadC2Decay` is a ground state. -/
theorem isGroundState_periodic1D
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hC2 : ∀ L : ℕ, ContDiff ℝ 2 (H_per L))
    (hPer : IsDiagonallyPeriodic1D H_per)
    (hDecay : HasBoundedSpreadC2Decay H_per)
    (hFerro : ∀ (L : ℕ) (i j : Fin (L + 1)) (x : Fin (L + 1) → ℝ),
      i ≠ j → coordSecondPartialDeriv (H_per L) i j x ≤ 0)
    (hNN : ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 2 → ℝ, coordSecondPartialDeriv (H_per 1) 0 1 x ≤ -η)
    (ω : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_per : Function.Periodic h 1)
    (hh_mono : Monotone fun t : ℝ ↦ t + h t)
    (hHull : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      SummableHullEulerLagrange H_per ω h θ ∧ hullEulerLagrangeOp H_per ω h θ = 0)
    (β : ℝ) :
    IsGroundState (periodic1DPotential H_per) (hullConfig1D ω h β) :=
  isGroundState_of_isFoliation hasFiniteMetricBalls_int
    (isFerromagnetic_periodic1DPotential hC2 hFerro)
    (isFoliation_hullConfig1D H_per ω hh_cont hh_per hh_mono
      (isEquilibrium_hullConfig1D_of_hullEulerLagrange_Ico hPer ω hh_per hHull))
    (isFerromagneticTransitive_periodic1DPotential (hC2 1) hNN (hullConfig1D ω h))
    (isSummableInteraction_periodic1D hDecay ω hh_cont hh_per) β

/-- **Theorem 14 (uniform `C²`-bound version)**: specialization assuming `∑ (L + 1)² M L < ∞`. -/
theorem isGroundState_periodic1D_of_uniformC2
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ}
    (hC2 : ∀ L : ℕ, ContDiff ℝ 2 (H_per L))
    (hPer : IsDiagonallyPeriodic1D H_per)
    (hBound : ∃ M : ℕ → ℝ, Summable (fun L : ℕ ↦ ((L + 1 : ℝ) ^ 2) * M L) ∧
      ∀ (L : ℕ) (x : Fin (L + 1) → ℝ),
        (∀ i : Fin (L + 1), |coordPartialDeriv (H_per L) i x| ≤ M L) ∧
        (∀ i j : Fin (L + 1), |coordSecondPartialDeriv (H_per L) i j x| ≤ M L))
    (hFerro : ∀ (L : ℕ) (i j : Fin (L + 1)) (x : Fin (L + 1) → ℝ),
      i ≠ j → coordSecondPartialDeriv (H_per L) i j x ≤ 0)
    (hNN : ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 2 → ℝ, coordSecondPartialDeriv (H_per 1) 0 1 x ≤ -η)
    (ω : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_per : Function.Periodic h 1)
    (hh_mono : Monotone fun t : ℝ ↦ t + h t)
    (hHull : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      SummableHullEulerLagrange H_per ω h θ ∧ hullEulerLagrangeOp H_per ω h θ = 0)
    (β : ℝ) :
    IsGroundState (periodic1DPotential H_per) (hullConfig1D ω h β) :=
  isGroundState_periodic1D hC2 hPer (hasBoundedSpreadC2Decay_of_uniformC2 hBound)
    hFerro hNN ω hh_cont hh_per hh_mono hHull β

/-- **Theorem 14 (finite-range corollary)** for finite-range `C²` diagonally `1`-periodic
models. -/
theorem isGroundState_periodic1D_of_finiteRange
    {H_per : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ} {L₀ : ℕ}
    (hC2 : ∀ L : ℕ, ContDiff ℝ 2 (H_per L))
    (hPer : IsDiagonallyPeriodic1D H_per)
    (hRange : ∀ L ≥ L₀, H_per L = 0)
    (hFerro : ∀ (L : ℕ) (i j : Fin (L + 1)) (x : Fin (L + 1) → ℝ),
      i ≠ j → coordSecondPartialDeriv (H_per L) i j x ≤ 0)
    (hNN : ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 2 → ℝ, coordSecondPartialDeriv (H_per 1) 0 1 x ≤ -η)
    (ω : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_per : Function.Periodic h 1)
    (hh_mono : Monotone fun t : ℝ ↦ t + h t)
    (hHull : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      SummableHullEulerLagrange H_per ω h θ ∧ hullEulerLagrangeOp H_per ω h θ = 0)
    (β : ℝ) :
    IsGroundState (periodic1DPotential H_per) (hullConfig1D ω h β) :=
  isGroundState_of_isFoliation hasFiniteMetricBalls_int
    (isFerromagnetic_periodic1DPotential hC2 hFerro)
    (isFoliation_hullConfig1D H_per ω hh_cont hh_per hh_mono
      (isEquilibrium_hullConfig1D_of_hullEulerLagrange_Ico hPer ω hh_per hHull))
    (isFerromagneticTransitive_periodic1DPotential (hC2 1) hNN (hullConfig1D ω h))
    (isSummableInteraction_periodic1D_of_finiteRange hRange (hullConfig1D ω h)) β

end Theorem14

end Papers.arxiv_1506_03582
