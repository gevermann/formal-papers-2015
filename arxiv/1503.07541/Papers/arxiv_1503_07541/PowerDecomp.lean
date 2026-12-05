module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "Stability and
   Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods",
   arXiv:1503.07541v1, https://arxiv.org/abs/1503.07541. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_07541.PolynomialRecast
public import Papers.arxiv_1503_07541.VectorLyapunov

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Overlapping Power-System Decomposition and WSCC 9-Bus Local Control

Formalization of the overlapping power-system decomposition of the recasted structure-preserving
polynomial DAE into `S = L + G - 1` overlapping subsystems sharing the reference generator speed
`ω_ref`, exact equilibrium-shifted isolated and pairwise-interaction polynomial splitting
(`powerDecompFsub` and `powerDecompHpair`), network-topology neighbor sparsity, and instantiation
on the WSCC 9-bus benchmark with the local generator-2 feedback controller under standard Lean
axioms.

## Main declarations

1. **Overlapping decomposition structure**: `powerDecompSubCount`, `powerDecompMSub`,
   `powerDecompPSub`, `refBus`, `refGen`, `subBus`, `subGen`, `refSpeedCoord`, `powerDecompIdx`,
   `powerDecompIdx_surjective`, `powerDecompGsub`, `powerDecompGsub_zero`,
   `powerDecomp_daeManifold_iff`.
2. **Equilibrium-shifted splitting**: `powerDecompFsub`, `powerDecompHpair`,
   `powerDecompFsub_zero`, `powerDecompHpair_eval_zero`, `powerDecomp_tangent_sub`,
   `powerDecomp_exact_poly`, `powerDecomp_hdecomp`, `powerDecomp_nbrSet_subset`.
3. **WSCC 9-bus instantiation and local controller**: `wscc9BusSubCount`, `wscc9BusIdx`,
   `wscc9BusFsub`, `wscc9BusGsub`, `wscc9BusHpair`, `wscc9Bus_hdecomp`,
   `wscc9Bus_sub7_not_mem_nbrSet_one`, `wscc9Bus_sub7_not_mem_nbrSet_six`,
   `wscc9Bus_sub7_mem_nbrSet_three`, `wscc9Bus_sub7_mem_nbrSet_five`,
   `wscc9Bus_sub7_nbrSet_eq`, `wscc9Bus_U70`, `wscc9Bus_U70_zero`,
   `wscc9Bus_U70_eval_recastMap`, `wscc9Bus_U70_tangent_sub`, `wscc9BusFullCtrl7`,
   `wscc9Bus_U70_tangent_full`, `wscc9BusFullCtrl7_hdecomp`.

## Source correspondence

* Source paper: Soumya Kundu and Marian Anghel, *Stability and Control of Power Systems using
  Vector Lyapunov Functions and Sum-of-Squares Methods*, `arXiv:1503.07541v1` (`ecc_v8.tex`).
* Problem formulation and overlapping decomposition (Section III, Eq. (9), Eq. (12)):
  `powerDecompIdx`, `powerDecompFsub`, `powerDecompGsub`, `powerDecompHpair`,
  `powerDecomp_exact_poly`, `powerDecomp_nbrSet_subset`.
* WSCC 9-bus overlapping subsystems and local control (Section VI.C–D, Eq. (30)): `wscc9BusIdx`,
  `wscc9BusFsub`, `wscc9BusGsub`, `wscc9BusHpair`, `wscc9Bus_U70`, `wscc9BusFullCtrl7`. (In the
  zero-based indexing of `PolynomialRecast`, buses `0..5` are the six loads, buses `6` and `7` are
  the two non-reference generators, and bus `8` is the reference generator, matching `{...,1}` in
  Fig. 1 and Eq. (30) where Fig. 1's caption prints "node 3"; thus generator 2 of `S_7` corresponds
  to subsystem index `7`.)
-/

@[expose] public section

open Filter MvPolynomial Set Topology

namespace Papers.arxiv_1503_07541

/-! ## 1. Overlapping Subsystem Dimensions and Coordinate Embeddings -/

section OverlappingDecomp

/-- Number of overlapping subsystems `S = L + G - 1` for `L` loads and `G` generators. -/
def powerDecompSubCount (L G : ℕ) : ℕ := L + G - 1

/-- Defining equality for `powerDecompSubCount`. -/
theorem powerDecompSubCount_def (L G : ℕ) : powerDecompSubCount L G = L + G - 1 := rfl

/-- `powerDecompSubCount L G` equals `recastConstrDim L G`. -/
theorem powerDecompSubCount_eq_recastConstrDim (L G : ℕ) :
    powerDecompSubCount L G = recastConstrDim L G := by
  rw [powerDecompSubCount_def, recastConstrDim_def]

/-- State dimension `m_i` of subsystem `i` (`3` for loads, `4` for non-reference generators). -/
def powerDecompMSub (L G : ℕ) (i : Fin (powerDecompSubCount L G)) : ℕ :=
  if i.1 < L then 3 else 4

/-- Defining equality for `powerDecompMSub`. -/
theorem powerDecompMSub_def (L G : ℕ) (i : Fin (powerDecompSubCount L G)) :
    powerDecompMSub L G i = if i.1 < L then 3 else 4 := rfl

/-- Subsystem state dimension is `3` for load subsystems (`i.1 < L`). -/
theorem powerDecompMSub_of_lt {L G : ℕ} {i : Fin (powerDecompSubCount L G)} (hi : i.1 < L) :
    powerDecompMSub L G i = 3 := by rw [powerDecompMSub_def, ite_eq_left hi]

/-- Subsystem state dimension is `4` for non-reference generator subsystems (`¬ i.1 < L`). -/
theorem powerDecompMSub_of_ge {L G : ℕ} {i : Fin (powerDecompSubCount L G)} (hi : ¬ i.1 < L) :
    powerDecompMSub L G i = 4 := by rw [powerDecompMSub_def, ite_eq_right hi]

/-- Every overlapping subsystem has at least `3` state coordinates. -/
theorem three_le_powerDecompMSub {L G : ℕ} (i : Fin (powerDecompSubCount L G)) :
    3 ≤ powerDecompMSub L G i := by rw [powerDecompMSub_def]; split_ifs <;> omega

/-- Number of algebraic equality constraints `p_i = 1` in each overlapping subsystem. -/
def powerDecompPSub (L G : ℕ) (_ : Fin (powerDecompSubCount L G)) : ℕ := 1

/-- Defining equality for `powerDecompPSub`. -/
theorem powerDecompPSub_def (L G : ℕ) (i : Fin (powerDecompSubCount L G)) :
    powerDecompPSub L G i = 1 := rfl

/-- Upper bound `i.1 < L + G - 1` for a subsystem index. -/
theorem subCount_lt {L G : ℕ} (i : Fin (powerDecompSubCount L G)) : i.1 < L + G - 1 :=
  lt_of_lt_of_eq i.2 (powerDecompSubCount_def L G)

/-- Upper bound on a subsystem coordinate index. -/
theorem mSub_lt {L G : ℕ} {i : Fin (powerDecompSubCount L G)}
    (a : Fin (powerDecompMSub L G i)) : a.1 < if i.1 < L then 3 else 4 :=
  lt_of_lt_of_eq a.2 (powerDecompMSub_def L G i)

/-- Upper bound on a recasted full-state coordinate index. -/
theorem recastDim_lt {L G : ℕ} (k : Fin (recastDim L G)) : k.1 < 2 * (L + G - 1) + G :=
  lt_of_lt_of_eq k.2 (recastDim_def L G)

/-- Upper bound on a recasted algebraic-constraint index. -/
theorem recastConstrDim_lt {L G : ℕ} (k : Fin (recastConstrDim L G)) : k.1 < L + G - 1 :=
  lt_of_lt_of_eq k.2 (recastConstrDim_def L G)

/-- Reference bus index `L + G - 1` in `Fin (L + G)` when `0 < G`. -/
def refBus (L G : ℕ) (hG : 0 < G) : Fin (L + G) := ⟨L + G - 1, by omega⟩

/-- Defining equality for `refBus`. -/
theorem refBus_def (L G : ℕ) (hG : 0 < G) : refBus L G hG = ⟨L + G - 1, by omega⟩ := rfl

/-- Reference generator index `G - 1` in `Fin G` when `0 < G`. -/
def refGen (G : ℕ) (hG : 0 < G) : Fin G := ⟨G - 1, by omega⟩

/-- Defining equality for `refGen`. -/
theorem refGen_def (G : ℕ) (hG : 0 < G) : refGen G hG = ⟨G - 1, by omega⟩ := rfl

/-- Non-reference bus index in `Fin (L + G)` associated with subsystem `i`. -/
def subBus (L G : ℕ) (i : Fin (powerDecompSubCount L G)) : Fin (L + G) :=
  ⟨i.1, by have := subCount_lt i; omega⟩

/-- Defining equality for `subBus`. -/
theorem subBus_def (L G : ℕ) (i : Fin (powerDecompSubCount L G)) :
    subBus L G i = ⟨i.1, by have := subCount_lt i; omega⟩ := rfl

private lemma subBus_injective (L G : ℕ) : Function.Injective (subBus L G) := fun _ _ hij ↦
  Fin.ext (by have hv := congrArg Fin.val hij; rw [subBus_def, subBus_def] at hv; exact hv)

private lemma subBus_ne_refBus (L G : ℕ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    subBus L G i ≠ refBus L G hG := by
  intro h; have hi := subCount_lt i; have hv := congrArg Fin.val h
  rw [subBus_def, refBus_def] at hv; dsimp at hv; omega

/-- Generator index in `Fin G` for a non-reference generator subsystem `i` (`¬ i.1 < L`). -/
def subGen (L G : ℕ) (i : Fin (powerDecompSubCount L G)) (hi : ¬ i.1 < L) : Fin G :=
  ⟨i.1 - L, by have := subCount_lt i; omega⟩

/-- Defining equality for `subGen`. -/
theorem subGen_def (L G : ℕ) (i : Fin (powerDecompSubCount L G)) (hi : ¬ i.1 < L) :
    subGen L G i hi = ⟨i.1 - L, by have := subCount_lt i; omega⟩ := rfl

/-- Coordinate index of the shared reference generator speed `ω_ref` in `Fin (recastDim L G)`. -/
def refSpeedCoord (L G : ℕ) (hG : 0 < G) : Fin (recastDim L G) :=
  ⟨2 * (L + G - 1) + (G - 1), lt_of_lt_of_eq (by omega) (recastDim_def L G).symm⟩

/-- Defining equality for `refSpeedCoord`. -/
theorem refSpeedCoord_def (L G : ℕ) (hG : 0 < G) : refSpeedCoord L G hG =
    ⟨2 * (L + G - 1) + (G - 1), lt_of_lt_of_eq (by omega) (recastDim_def L G).symm⟩ := rfl

/-- Raw natural-number coordinate map underlying `powerDecompIdx`. -/
def powerDecompIdxNat (L G i a : ℕ) : ℕ :=
  if a = 0 then 2 * i else if a = 1 then 2 * i + 1
  else if a = 2 then if i < L then 2 * (L + G - 1) + (G - 1) else 2 * (L + G - 1) + (i - L)
  else 2 * (L + G - 1) + (G - 1)

/-- Coordinate embedding from subsystem `i`'s local state space into `Fin (recastDim L G)`. -/
def powerDecompIdx (L G : ℕ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    Fin (powerDecompMSub L G i) ↪ Fin (recastDim L G) where
  toFun a := ⟨powerDecompIdxNat L G i.1 a.1, by
    have hi := subCount_lt i; have ha := mSub_lt a
    refine lt_of_lt_of_eq ?_ (recastDim_def L G).symm
    dsimp [powerDecompIdxNat]; split_ifs <;> omega⟩
  inj' a b hab := by
    have hi := subCount_lt i
    have hv : powerDecompIdxNat L G i.1 a.1 = powerDecompIdxNat L G i.1 b.1 :=
      congrArg Fin.val hab
    clear hab
    rcases a with ⟨av, ha'⟩; rcases b with ⟨bv, hb'⟩
    have ha : av < if i.1 < L then 3 else 4 := lt_of_lt_of_eq ha' (powerDecompMSub_def L G i)
    have hb : bv < if i.1 < L then 3 else 4 := lt_of_lt_of_eq hb' (powerDecompMSub_def L G i)
    dsimp [powerDecompIdxNat] at hv
    ext; dsimp only
    by_cases hiL : i.1 < L
    · rw [ite_eq_left hiL] at ha hb hv
      interval_cases av <;> interval_cases bv <;> simp at ha hb hv <;> omega
    · rw [ite_eq_right hiL] at ha hb hv
      interval_cases av <;> interval_cases bv <;> simp at ha hb hv <;> omega

/-- Defining equality for `powerDecompIdx` applied to a coordinate `a`. -/
theorem powerDecompIdx_def (L G : ℕ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G))
    (a : Fin (powerDecompMSub L G i)) :
    (powerDecompIdx L G hG i a).1 =
      if a.1 = 0 then 2 * i.1 else if a.1 = 1 then 2 * i.1 + 1
      else if a.1 = 2 then
        if i.1 < L then 2 * (L + G - 1) + (G - 1) else 2 * (L + G - 1) + (i.1 - L)
      else 2 * (L + G - 1) + (G - 1) := rfl

/-- Coordinate `0` of subsystem `i` maps to `2 * i.1` (`sin δ̃_i`). -/
@[simp]
theorem powerDecompIdx_apply_zero (L G : ℕ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    powerDecompIdx L G hG i ⟨0, by have := three_le_powerDecompMSub i; omega⟩ =
      ⟨2 * i.1, lt_of_lt_of_eq (by have := subCount_lt i; omega) (recastDim_def L G).symm⟩ := by
  ext; rw [powerDecompIdx_def]; simp

/-- Coordinate `1` of subsystem `i` maps to `2 * i.1 + 1` (`1 - cos δ̃_i`). -/
@[simp]
theorem powerDecompIdx_apply_one (L G : ℕ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    powerDecompIdx L G hG i ⟨1, by have := three_le_powerDecompMSub i; omega⟩ =
      ⟨2 * i.1 + 1,
        lt_of_lt_of_eq (by have := subCount_lt i; omega) (recastDim_def L G).symm⟩ := by
  ext; rw [powerDecompIdx_def]; simp

/-- Coordinate `2` of a load subsystem (`i.1 < L`) maps to `refSpeedCoord L G hG` (`ω_ref`). -/
theorem powerDecompIdx_apply_two_of_lt (L G : ℕ) (hG : 0 < G)
    {i : Fin (powerDecompSubCount L G)} (hi : i.1 < L) :
    powerDecompIdx L G hG i ⟨2, by rw [powerDecompMSub_of_lt hi]; omega⟩ =
      refSpeedCoord L G hG := by
  ext; rw [powerDecompIdx_def, refSpeedCoord_def]; dsimp; rw [ite_eq_left hi]

/-- Coordinate `2` of a generator subsystem (`¬ i.1 < L`) maps to `2 * (L + G - 1) + (i.1 - L)`
(`ω̃_r`). -/
theorem powerDecompIdx_apply_two_of_ge (L G : ℕ) (hG : 0 < G)
    {i : Fin (powerDecompSubCount L G)} (hi : ¬ i.1 < L) :
    powerDecompIdx L G hG i ⟨2, by rw [powerDecompMSub_of_ge hi]; omega⟩ =
      ⟨2 * (L + G - 1) + (i.1 - L),
        lt_of_lt_of_eq (by have := subCount_lt i; omega) (recastDim_def L G).symm⟩ := by
  ext; rw [powerDecompIdx_def]; dsimp; rw [ite_eq_right hi]

/-- Coordinate `3` of a generator subsystem (`¬ i.1 < L`) maps to `refSpeedCoord L G hG`
(`ω_ref`). -/
theorem powerDecompIdx_apply_three (L G : ℕ) (hG : 0 < G)
    {i : Fin (powerDecompSubCount L G)} (hi : ¬ i.1 < L) :
    powerDecompIdx L G hG i ⟨3, by rw [powerDecompMSub_of_ge hi]; omega⟩ =
      refSpeedCoord L G hG := by
  ext; rw [powerDecompIdx_def, refSpeedCoord_def]; dsimp

/-- Joint surjectivity of `powerDecompIdx L G hG` onto `Fin (recastDim L G)` whenever `0 < G` and
`1 < L + G`. -/
theorem powerDecompIdx_surjective {L G : ℕ} (hG : 0 < G) (hLG : 1 < L + G)
    (a : Fin (recastDim L G)) :
    ∃ (i : Fin (powerDecompSubCount L G)) (b : Fin (powerDecompMSub L G i)),
      powerDecompIdx L G hG i b = a := by
  have ha := recastDim_lt a
  by_cases h1 : a.1 < 2 * (L + G - 1)
  · let i : Fin (powerDecompSubCount L G) :=
      ⟨a.1 / 2, lt_of_lt_of_eq (by omega) (powerDecompSubCount_def L G).symm⟩
    by_cases hmod : a.1 % 2 = 0
    · refine ⟨i, ⟨0, by have := three_le_powerDecompMSub i; omega⟩, ?_⟩
      ext; rw [powerDecompIdx_apply_zero]; dsimp [i]; omega
    · refine ⟨i, ⟨1, by have := three_le_powerDecompMSub i; omega⟩, ?_⟩
      ext; rw [powerDecompIdx_apply_one]; dsimp [i]; omega
  · let r : ℕ := a.1 - 2 * (L + G - 1)
    by_cases hr : r < G - 1
    · let i : Fin (powerDecompSubCount L G) :=
        ⟨L + r, lt_of_lt_of_eq (by omega) (powerDecompSubCount_def L G).symm⟩
      have hiL : ¬ i.1 < L := by dsimp [i]; omega
      refine ⟨i, ⟨2, by rw [powerDecompMSub_of_ge hiL]; omega⟩, ?_⟩
      ext; rw [powerDecompIdx_apply_two_of_ge L G hG hiL]; dsimp [i, r]; omega
    · let i : Fin (powerDecompSubCount L G) :=
        ⟨0, lt_of_lt_of_eq (by omega) (powerDecompSubCount_def L G).symm⟩
      by_cases h0 : 0 < L
      · refine ⟨i, ⟨2, by rw [powerDecompMSub_of_lt h0]; omega⟩, ?_⟩
        rw [powerDecompIdx_apply_two_of_lt L G hG h0, refSpeedCoord_def]; ext; dsimp [r]; omega
      · refine ⟨i, ⟨3, by rw [powerDecompMSub_of_ge h0]; omega⟩, ?_⟩
        rw [powerDecompIdx_apply_three L G hG h0, refSpeedCoord_def]; ext; dsimp [r]; omega

/-- Algebraic equality constraint polynomial `z_{i,0}^2 + z_{i,1}^2 - 2 z_{i,1}` for each
overlapping subsystem `i`. -/
noncomputable def powerDecompGsub (L G : ℕ) (i : Fin (powerDecompSubCount L G))
    (_ : Fin (powerDecompPSub L G i)) : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  MvPolynomial.X ⟨0, by have := three_le_powerDecompMSub i; omega⟩ ^ 2 +
    MvPolynomial.X ⟨1, by have := three_le_powerDecompMSub i; omega⟩ ^ 2 -
    2 * MvPolynomial.X ⟨1, by have := three_le_powerDecompMSub i; omega⟩

/-- Defining equality for `powerDecompGsub`. -/
theorem powerDecompGsub_def (L G : ℕ) (i : Fin (powerDecompSubCount L G))
    (r : Fin (powerDecompPSub L G i)) :
    powerDecompGsub L G i r =
      MvPolynomial.X ⟨0, by have := three_le_powerDecompMSub i; omega⟩ ^ 2 +
        MvPolynomial.X ⟨1, by have := three_le_powerDecompMSub i; omega⟩ ^ 2 -
        2 * MvPolynomial.X ⟨1, by have := three_le_powerDecompMSub i; omega⟩ := rfl

/-- Lifting `powerDecompGsub L G i r` along `powerDecompIdx` recovers `recastConstraints`. -/
theorem powerDecompGsub_rename {L G : ℕ} (hG : 0 < G) (i : Fin (powerDecompSubCount L G))
    (r : Fin (powerDecompPSub L G i)) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (powerDecompGsub L G i r) =
      recastConstraints L G
        ⟨i.1, lt_of_lt_of_eq (subCount_lt i) (recastConstrDim_def L G).symm⟩ := by
  rw [powerDecompGsub_def, recastConstraints_def]
  simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, MvPolynomial.rename_X,
    powerDecompIdx_apply_zero, powerDecompIdx_apply_one]

/-- The origin `0` satisfies every subsystem constraint `powerDecompGsub L G i`. -/
theorem powerDecompGsub_zero (L G : ℕ) (i : Fin (powerDecompSubCount L G)) :
    evalVec (powerDecompGsub L G i) 0 = 0 := by
  rw [evalVec_eq_zero_iff]; intro r; rw [powerDecompGsub_def]
  simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, MvPolynomial.eval_X]; norm_num

/-- Full DAE constraint manifold `daeManifold (recastConstraints L G)` coincides with the
intersection of the subsystem constraint manifolds under `subProj`. -/
theorem powerDecomp_daeManifold_iff {L G : ℕ} (hG : 0 < G)
    (z : EuclideanSpace ℝ (Fin (recastDim L G))) :
    z ∈ daeManifold (recastConstraints L G) ↔
      ∀ i : Fin (powerDecompSubCount L G),
        subProj (powerDecompIdx L G hG i) z ∈ daeManifold (powerDecompGsub L G i) := by
  simp only [mem_daeManifold_iff_eval]
  refine ⟨fun h i r ↦ ?_, fun h k ↦ ?_⟩
  · have hsub : MvPolynomial.eval (subProj (powerDecompIdx L G hG i) z).ofLp
        (powerDecompGsub L G i r) = MvPolynomial.eval z.ofLp
          (MvPolynomial.rename (powerDecompIdx L G hG i) (powerDecompGsub L G i r)) := by
      rw [MvPolynomial.eval_rename]; rfl
    rw [hsub, powerDecompGsub_rename]; exact h _
  · let i : Fin (powerDecompSubCount L G) :=
      ⟨k.1, lt_of_lt_of_eq (recastConstrDim_lt k) (powerDecompSubCount_def L G).symm⟩
    let r : Fin (powerDecompPSub L G i) := ⟨0, by rw [powerDecompPSub_def]; omega⟩
    have hren := congrArg (MvPolynomial.eval z.ofLp) (powerDecompGsub_rename hG i r)
    have heq : (⟨i.1, lt_of_lt_of_eq (subCount_lt i) (recastConstrDim_def L G).symm⟩ :
        Fin (recastConstrDim L G)) = k := Fin.ext rfl
    rw [heq] at hren; rw [← hren, MvPolynomial.eval_rename]; exact h i r

end OverlappingDecomp

/-! ## 2. Equilibrium-Shifted Isolated and Pairwise Polynomial Decomposition -/

section ExactSplitting

/-- Local `sin δ̃_i` polynomial `X 0` on subsystem `i`. -/
noncomputable def subSinPoly (L G : ℕ) (i : Fin (powerDecompSubCount L G)) :
    MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  MvPolynomial.X ⟨0, by have := three_le_powerDecompMSub i; omega⟩

/-- Local `cos δ̃_i` polynomial `1 - X 1` on subsystem `i`. -/
noncomputable def subCosPoly (L G : ℕ) (i : Fin (powerDecompSubCount L G)) :
    MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  1 - MvPolynomial.X ⟨1, by have := three_le_powerDecompMSub i; omega⟩

/-- Subsystem polynomial representative of `cos(δ̃_i - δ̃_ref + α)`. -/
noncomputable def subCosDiffToRefPoly (L G : ℕ) (i : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  MvPolynomial.C (Real.cos α) * subCosPoly L G i - MvPolynomial.C (Real.sin α) * subSinPoly L G i

/-- Subsystem polynomial representative of `cos(δ̃_ref - δ̃_i + α)`. -/
noncomputable def subCosDiffFromRefPoly (L G : ℕ) (i : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  MvPolynomial.C (Real.cos α) * subCosPoly L G i + MvPolynomial.C (Real.sin α) * subSinPoly L G i

/-- Shifted pairwise cosine-difference interaction `cos(δ̃_i - δ̃_j + α) - cos α`. -/
noncomputable def pairDeltaCosDiff (L G : ℕ) (i j : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial (Fin (powerDecompMSub L G i) ⊕ Fin (powerDecompMSub L G j)) ℝ :=
  let si : MvPolynomial _ ℝ :=
    MvPolynomial.X (Sum.inl ⟨0, by have := three_le_powerDecompMSub i; omega⟩)
  let ci : MvPolynomial _ ℝ :=
    1 - MvPolynomial.X (Sum.inl ⟨1, by have := three_le_powerDecompMSub i; omega⟩)
  let sj : MvPolynomial _ ℝ :=
    MvPolynomial.X (Sum.inr ⟨0, by have := three_le_powerDecompMSub j; omega⟩)
  let cj : MvPolynomial _ ℝ :=
    1 - MvPolynomial.X (Sum.inr ⟨1, by have := three_le_powerDecompMSub j; omega⟩)
  MvPolynomial.C (Real.cos α) * (ci * cj + si * sj - 1) -
    MvPolynomial.C (Real.sin α) * (si * cj - ci * sj)

/-- Shifted reference-to-neighbor cosine-difference interaction `cos(δ̃_ref - δ̃_j + α) - cos α`. -/
noncomputable def pairDeltaCosDiffFromRef (L G : ℕ) (i j : Fin (powerDecompSubCount L G))
    (α : ℝ) : MvPolynomial (Fin (powerDecompMSub L G i) ⊕ Fin (powerDecompMSub L G j)) ℝ :=
  let sj : MvPolynomial _ ℝ :=
    MvPolynomial.X (Sum.inr ⟨0, by have := three_le_powerDecompMSub j; omega⟩)
  let cj : MvPolynomial _ ℝ :=
    1 - MvPolynomial.X (Sum.inr ⟨1, by have := three_le_powerDecompMSub j; omega⟩)
  MvPolynomial.C (Real.cos α) * (cj - 1) + MvPolynomial.C (Real.sin α) * sj

/-- Isolated reference-generator acceleration polynomial inside subsystem `i`. -/
noncomputable def subRefGenAccel {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  let ωref : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
    if hiL : i.1 < L then MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_lt hiL]; omega⟩
    else MvPolynomial.X ⟨3, by rw [powerDecompMSub_of_ge hiL]; omega⟩
  let refB := refBus L G hG; let busi := subBus L G i
  let α := δs refB - δs busi - net.theta refB busi
  MvPolynomial.C (1 / net.M (refGen G hG)) * (-MvPolynomial.C (net.D refB) * ωref -
    MvPolynomial.C (net.E refB * net.E busi * net.Y refB busi) *
      (subCosDiffFromRefPoly L G i α - MvPolynomial.C (Real.cos α)))

/-- Isolated non-reference generator acceleration polynomial inside generator subsystem `i`. -/
noncomputable def subGenAccel {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G))
    (hiL : ¬ i.1 < L) : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  let ωr : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
    MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_ge hiL]; omega⟩ +
      MvPolynomial.X ⟨3, by rw [powerDecompMSub_of_ge hiL]; omega⟩
  let refB := refBus L G hG; let busi := subBus L G i
  let α := δs busi - δs refB - net.theta busi refB
  MvPolynomial.C (1 / net.M (subGen L G i hiL)) * (-MvPolynomial.C (net.D busi) * ωr -
    MvPolynomial.C (net.E busi * net.E refB * net.Y busi refB) *
      (subCosDiffToRefPoly L G i α - MvPolynomial.C (Real.cos α)))

/-- Isolated load relative-angle rate polynomial inside load subsystem `i`. -/
noncomputable def subLoadAngleRate {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G))
    (hiL : i.1 < L) : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  let ωref : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
    MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_lt hiL]; omega⟩
  let refB := refBus L G hG; let busi := subBus L G i
  let α := δs busi - δs refB - net.theta busi refB
  MvPolynomial.C (1 / net.D busi) * (-MvPolynomial.C (net.E busi * net.E refB * net.Y busi refB) *
    (subCosDiffToRefPoly L G i α - MvPolynomial.C (Real.cos α))) - ωref

/-- Isolated subsystem vector field `F_i` for the overlapping power-system decomposition. -/
noncomputable def powerDecompFsub {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G))
    (a : Fin (powerDecompMSub L G i)) : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
  if hiL : i.1 < L then
    if a.1 = 0 then subCosPoly L G i * subLoadAngleRate net δs hG i hiL
    else if a.1 = 1 then subSinPoly L G i * subLoadAngleRate net δs hG i hiL
    else subRefGenAccel net δs hG i
  else
    let ωtilde : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
      MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_ge hiL]; omega⟩
    if a.1 = 0 then subCosPoly L G i * ωtilde
    else if a.1 = 1 then subSinPoly L G i * ωtilde
    else if a.1 = 2 then subGenAccel net δs hG i hiL - subRefGenAccel net δs hG i
    else subRefGenAccel net δs hG i

/-- Defining equality for `powerDecompFsub`. -/
theorem powerDecompFsub_def {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) (a : Fin (powerDecompMSub L G i)) :
    powerDecompFsub net δs hG i a =
      if hiL : i.1 < L then
        if a.1 = 0 then subCosPoly L G i * subLoadAngleRate net δs hG i hiL
        else if a.1 = 1 then subSinPoly L G i * subLoadAngleRate net δs hG i hiL
        else subRefGenAccel net δs hG i
      else
        let ωtilde : MvPolynomial (Fin (powerDecompMSub L G i)) ℝ :=
          MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_ge hiL]; omega⟩
        if a.1 = 0 then subCosPoly L G i * ωtilde
        else if a.1 = 1 then subSinPoly L G i * ωtilde
        else if a.1 = 2 then subGenAccel net δs hG i hiL - subRefGenAccel net δs hG i
        else subRefGenAccel net δs hG i := rfl

/-- Pairwise interaction polynomial `H_{ij}` for the overlapping power-system decomposition. -/
noncomputable def powerDecompHpair {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i j : Fin (powerDecompSubCount L G))
    (a : Fin (powerDecompMSub L G i)) :
    MvPolynomial (Fin (powerDecompMSub L G i) ⊕ Fin (powerDecompMSub L G j)) ℝ :=
  if i = j then 0 else
    let busi := subBus L G i; let busj := subBus L G j; let refB := refBus L G hG
    let hRefTerm :
        MvPolynomial (Fin (powerDecompMSub L G i) ⊕ Fin (powerDecompMSub L G j)) ℝ :=
      -MvPolynomial.C (1 / net.M (refGen G hG)) *
        MvPolynomial.C (net.E refB * net.E busj * net.Y refB busj) *
        pairDeltaCosDiffFromRef L G i j (δs refB - δs busj - net.theta refB busj)
    if hiL : i.1 < L then
      let hLoadTerm := -MvPolynomial.C (1 / net.D busi) *
        MvPolynomial.C (net.E busi * net.E busj * net.Y busi busj) *
        pairDeltaCosDiff L G i j (δs busi - δs busj - net.theta busi busj)
      if a.1 = 0 then
        (1 - MvPolynomial.X (Sum.inl ⟨1, by have := three_le_powerDecompMSub i; omega⟩)) *
          hLoadTerm
      else if a.1 = 1 then
        MvPolynomial.X (Sum.inl ⟨0, by have := three_le_powerDecompMSub i; omega⟩) * hLoadTerm
      else hRefTerm
    else if a.1 = 0 then 0 else if a.1 = 1 then 0 else if a.1 = 2 then
      -MvPolynomial.C (1 / net.M (subGen L G i hiL)) *
        MvPolynomial.C (net.E busi * net.E busj * net.Y busi busj) *
        pairDeltaCosDiff L G i j (δs busi - δs busj - net.theta busi busj) - hRefTerm
    else hRefTerm

/-- Defining equality for `powerDecompHpair`. -/
theorem powerDecompHpair_def {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i j : Fin (powerDecompSubCount L G)) (a : Fin (powerDecompMSub L G i)) :
    powerDecompHpair net δs hG i j a =
      if i = j then 0 else
        let busi := subBus L G i; let busj := subBus L G j; let refB := refBus L G hG
        let hRefTerm :
            MvPolynomial (Fin (powerDecompMSub L G i) ⊕ Fin (powerDecompMSub L G j)) ℝ :=
          -MvPolynomial.C (1 / net.M (refGen G hG)) *
            MvPolynomial.C (net.E refB * net.E busj * net.Y refB busj) *
            pairDeltaCosDiffFromRef L G i j (δs refB - δs busj - net.theta refB busj)
        if hiL : i.1 < L then
          let hLoadTerm := -MvPolynomial.C (1 / net.D busi) *
            MvPolynomial.C (net.E busi * net.E busj * net.Y busi busj) *
            pairDeltaCosDiff L G i j (δs busi - δs busj - net.theta busi busj)
          if a.1 = 0 then
            (1 - MvPolynomial.X (Sum.inl ⟨1, by have := three_le_powerDecompMSub i; omega⟩)) *
              hLoadTerm
          else if a.1 = 1 then
            MvPolynomial.X (Sum.inl ⟨0, by have := three_le_powerDecompMSub i; omega⟩) * hLoadTerm
          else hRefTerm
        else if a.1 = 0 then 0 else if a.1 = 1 then 0 else if a.1 = 2 then
          -MvPolynomial.C (1 / net.M (subGen L G i hiL)) *
            MvPolynomial.C (net.E busi * net.E busj * net.Y busi busj) *
            pairDeltaCosDiff L G i j (δs busi - δs busj - net.theta busi busj) - hRefTerm
        else hRefTerm := rfl

/-- Self-interaction `H_{ii}` vanishes identically. -/
@[simp]
theorem powerDecompHpair_self {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) (a : Fin (powerDecompMSub L G i)) :
    powerDecompHpair net δs hG i i a = 0 := by
  rw [powerDecompHpair_def, ite_eq_left rfl]

private lemma eval_zero_subCosDiffToRef (L G : ℕ) (i : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial.eval 0 (subCosDiffToRefPoly L G i α) = Real.cos α := by
  dsimp [subCosDiffToRefPoly, subCosPoly, subSinPoly]
  simp only [map_sub, map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply]
  ring

private lemma eval_zero_subCosDiffFromRef (L G : ℕ) (i : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial.eval 0 (subCosDiffFromRefPoly L G i α) = Real.cos α := by
  dsimp [subCosDiffFromRefPoly, subCosPoly, subSinPoly]
  simp only [map_add, map_sub, map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Pi.zero_apply]
  ring

private lemma eval_zero_subRefGenAccel {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    MvPolynomial.eval 0 (subRefGenAccel net δs hG i) = 0 := by
  dsimp [subRefGenAccel]
  simp only [map_mul, map_sub, map_neg, MvPolynomial.eval_C, eval_zero_subCosDiffFromRef,
    sub_self, mul_zero, sub_zero]
  split_ifs <;> simp only [MvPolynomial.eval_X, Pi.zero_apply, mul_zero]

private lemma eval_zero_subGenAccel {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) (hiL : ¬ i.1 < L) :
    MvPolynomial.eval 0 (subGenAccel net δs hG i hiL) = 0 := by
  dsimp [subGenAccel]
  simp only [map_mul, map_sub, map_neg, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Pi.zero_apply, add_zero, mul_zero, eval_zero_subCosDiffToRef, sub_self]

private lemma eval_zero_subLoadAngleRate {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) (hiL : i.1 < L) :
    MvPolynomial.eval 0 (subLoadAngleRate net δs hG i hiL) = 0 := by
  dsimp [subLoadAngleRate]
  simp only [map_sub, map_mul, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply,
    eval_zero_subCosDiffToRef, sub_self, mul_zero]

/-- The origin `0` is an equilibrium of every isolated subsystem vector field `powerDecompFsub`. -/
theorem powerDecompFsub_zero {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    evalVec (powerDecompFsub net δs hG i) 0 = 0 := by
  rw [evalVec_eq_zero_iff]; intro a; rw [powerDecompFsub_def]; dsimp only
  have hz : (0 : EuclideanSpace ℝ (Fin (powerDecompMSub L G i))).ofLp = 0 := rfl
  rw [hz]
  split_ifs <;> simp only [map_mul, map_sub, eval_zero_subLoadAngleRate, eval_zero_subRefGenAccel,
    eval_zero_subGenAccel, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, sub_zero]

/-- Every pairwise interaction polynomial `powerDecompHpair` vanishes at the origin `(0, 0)`. -/
theorem powerDecompHpair_eval_zero {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i j : Fin (powerDecompSubCount L G)) (a : Fin (powerDecompMSub L G i)) :
    MvPolynomial.eval 0 (powerDecompHpair net δs hG i j a) = 0 := by
  have h1 : MvPolynomial.eval 0 (pairDeltaCosDiff L G i j
      (δs (subBus L G i) - δs (subBus L G j) - net.theta (subBus L G i) (subBus L G j))) = 0 := by
    dsimp [pairDeltaCosDiff]
    simp only [map_sub, map_add, map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply]; ring
  have h2 : MvPolynomial.eval 0 (pairDeltaCosDiffFromRef L G i j
      (δs (refBus L G hG) - δs (subBus L G j) - net.theta (refBus L G hG) (subBus L G j))) =
      0 := by
    dsimp [pairDeltaCosDiffFromRef]
    simp only [map_add, map_sub, map_mul, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply]; ring
  rw [powerDecompHpair_def]; dsimp only
  split_ifs <;> simp only [map_zero, map_sub, map_mul, map_neg, map_one, MvPolynomial.eval_X,
    Pi.zero_apply, h1, h2, mul_zero, sub_zero]

/-- Every isolated subsystem vector field `powerDecompFsub` is algebraically tangent to the
subsystem manifold `powerDecompGsub`. -/
theorem powerDecomp_tangent_sub {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    polyLieDeriv (powerDecompFsub net δs hG i)
      (powerDecompGsub L G i ⟨0, by rw [powerDecompPSub_def]; omega⟩) = 0 := by
  rw [polyLieDeriv_def]
  let a0 : Fin (powerDecompMSub L G i) := ⟨0, by have := three_le_powerDecompMSub i; omega⟩
  let a1 : Fin (powerDecompMSub L G i) := ⟨1, by have := three_le_powerDecompMSub i; omega⟩
  have ha01 : a0 ≠ a1 := fun h ↦ by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
  have hcon : powerDecompGsub L G i ⟨0, by rw [powerDecompPSub_def]; omega⟩ =
      MvPolynomial.X a0 ^ 2 + MvPolynomial.X a1 ^ 2 - MvPolynomial.C 2 * MvPolynomial.X a1 := by
    rw [powerDecompGsub_def, map_ofNat]
  have hp : ∀ k : Fin (powerDecompMSub L G i), k ≠ a0 → k ≠ a1 →
      MvPolynomial.pderiv k (powerDecompGsub L G i ⟨0, by rw [powerDecompPSub_def]; omega⟩) = 0 :=
    fun k h0 h1 ↦ by
      rw [hcon, map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm h0),
        MvPolynomial.pderiv_X_of_ne (Ne.symm h1)]; simp
  have hp0 : MvPolynomial.pderiv a0
      (powerDecompGsub L G i ⟨0, by rw [powerDecompPSub_def]; omega⟩) = 2 * MvPolynomial.X a0 := by
    rw [hcon, map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne ha01.symm]; norm_num
  have hp1 : MvPolynomial.pderiv a1
      (powerDecompGsub L G i ⟨0, by rw [powerDecompPSub_def]; omega⟩) =
      2 * (MvPolynomial.X a1 - 1) := by
    rw [hcon, map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne ha01, MvPolynomial.pderiv_X_self]
    norm_num [map_ofNat]; ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha01.symm, Finset.mem_univ a1⟩),
    Finset.sum_eq_zero (fun k hk ↦ by
      have hk1 := Finset.mem_erase.mp hk
      rw [hp k (Finset.mem_erase.mp hk1.2).1 hk1.1, zero_mul]),
    add_zero, hp0, hp1, powerDecompFsub_def, powerDecompFsub_def]
  dsimp only [a0, a1]
  by_cases hiL : i.1 < L
  · rw [dite_eq_left hiL, dite_eq_left hiL, ite_eq_left rfl,
      ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl]
    dsimp [subCosPoly, subSinPoly]; ring
  · rw [dite_eq_right hiL, dite_eq_right hiL, ite_eq_left rfl,
      ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl]
    dsimp [subCosPoly, subSinPoly]; ring

private lemma sinPoly_subBus {L G : ℕ} (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    sinPoly L G (subBus L G i) = MvPolynomial.X
      ⟨2 * i.1, lt_of_lt_of_eq (by have := subCount_lt i; omega) (recastDim_def L G).symm⟩ := by
  have hi : (subBus L G i).1 < L + G - 1 := by rw [subBus_def]; exact subCount_lt i
  rw [sinPoly_def, dite_eq_left hi]; rfl

private lemma cosPoly_subBus {L G : ℕ} (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    cosPoly L G (subBus L G i) = 1 - MvPolynomial.X
      ⟨2 * i.1 + 1, lt_of_lt_of_eq (by have := subCount_lt i; omega) (recastDim_def L G).symm⟩ := by
  have hi : (subBus L G i).1 < L + G - 1 := by rw [subBus_def]; exact subCount_lt i
  rw [cosPoly_def, dite_eq_left hi]; rfl

private lemma rename_subSinPoly {L G : ℕ} (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (subSinPoly L G i) =
      sinPoly L G (subBus L G i) := by
  dsimp [subSinPoly]; rw [MvPolynomial.rename_X, powerDecompIdx_apply_zero, sinPoly_subBus hG]

private lemma rename_subCosPoly {L G : ℕ} (hG : 0 < G) (i : Fin (powerDecompSubCount L G)) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (subCosPoly L G i) =
      cosPoly L G (subBus L G i) := by
  dsimp [subCosPoly]; rw [map_sub, map_one, MvPolynomial.rename_X, powerDecompIdx_apply_one,
    cosPoly_subBus hG]

private lemma sinPoly_refBus {L G : ℕ} (hG : 0 < G) : sinPoly L G (refBus L G hG) = 0 := by
  rw [sinPoly_def, dite_eq_right (by rw [refBus_def]; dsimp; omega)]

private lemma cosPoly_refBus {L G : ℕ} (hG : 0 < G) : cosPoly L G (refBus L G hG) = 1 := by
  rw [cosPoly_def, dite_eq_right (by rw [refBus_def]; dsimp; omega)]

private lemma rename_subCosDiffToRef {L G : ℕ} (hG : 0 < G)
    (i : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (subCosDiffToRefPoly L G i α) =
      recastCosDiffPoly L G α (subBus L G i) (refBus L G hG) := by
  dsimp [subCosDiffToRefPoly]
  rw [map_sub, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C, rename_subCosPoly,
    rename_subSinPoly, recastCosDiffPoly_def, sinPoly_refBus hG, cosPoly_refBus hG]
  ring

private lemma rename_subCosDiffFromRef {L G : ℕ} (hG : 0 < G)
    (i : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (subCosDiffFromRefPoly L G i α) =
      recastCosDiffPoly L G α (refBus L G hG) (subBus L G i) := by
  dsimp [subCosDiffFromRefPoly]
  rw [map_add, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C, rename_subCosPoly,
    rename_subSinPoly, recastCosDiffPoly_def, sinPoly_refBus hG, cosPoly_refBus hG]; ring

private lemma rename_pairDeltaCosDiff {L G : ℕ} (hG : 0 < G)
    (i j : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
        (pairDeltaCosDiff L G i j α) =
      recastCosDiffPoly L G α (subBus L G i) (subBus L G j) - MvPolynomial.C (Real.cos α) := by
  rw [recastCosDiffPoly_def, sinPoly_subBus hG i, sinPoly_subBus hG j, cosPoly_subBus hG i,
    cosPoly_subBus hG j]
  dsimp [pairDeltaCosDiff]
  simp only [map_sub, map_add, map_mul, map_one, MvPolynomial.rename_C, MvPolynomial.rename_X,
    Sum.elim_inl, Sum.elim_inr, powerDecompIdx_apply_zero, powerDecompIdx_apply_one]; ring

private lemma rename_pairDeltaCosDiffFromRef {L G : ℕ} (hG : 0 < G)
    (i j : Fin (powerDecompSubCount L G)) (α : ℝ) :
    MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
        (pairDeltaCosDiffFromRef L G i j α) =
      recastCosDiffPoly L G α (refBus L G hG) (subBus L G j) - MvPolynomial.C (Real.cos α) := by
  rw [recastCosDiffPoly_def, sinPoly_refBus hG, cosPoly_refBus hG, sinPoly_subBus hG j,
    cosPoly_subBus hG j]
  dsimp [pairDeltaCosDiffFromRef]
  simp only [map_add, map_sub, map_mul, map_one, MvPolynomial.rename_C, MvPolynomial.rename_X,
    Sum.elim_inr, powerDecompIdx_apply_zero, powerDecompIdx_apply_one]; ring

private lemma sum_erase_subBus {α : Type*} [AddCommMonoid α] {L G : ℕ} (hG : 0 < G)
    (i : Fin (powerDecompSubCount L G)) (f : Fin (L + G) → α) :
    ∑ ℓ ∈ Finset.univ.erase (subBus L G i), f ℓ =
      f (refBus L G hG) + ∑ j ∈ Finset.univ.erase i, f (subBus L G j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
    ⟨(subBus_ne_refBus L G hG i).symm, Finset.mem_univ _⟩)]
  congr 1; symm
  refine Finset.sum_bij (fun j _ ↦ subBus L G j) (fun j hj ↦ Finset.mem_erase.mpr
      ⟨subBus_ne_refBus L G hG j, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (subBus_injective L G h), Finset.mem_univ _⟩⟩)
    (fun _ _ _ _ h ↦ subBus_injective L G h) (fun ℓ hℓ ↦ ?_) (fun _ _ ↦ rfl)
  have h1 := Finset.mem_erase.mp hℓ; have h2 := Finset.mem_erase.mp h1.2
  have hlt : ℓ.1 < L + G - 1 := by
    have hne : ℓ.1 ≠ L + G - 1 := fun hv ↦ h1.1 (Fin.ext (by dsimp [refBus]; exact hv)); omega
  exact ⟨⟨ℓ.1, lt_of_lt_of_eq hlt (powerDecompSubCount_def L G).symm⟩, Finset.mem_erase.mpr
    ⟨fun h ↦ h2.1 (Fin.ext (by dsimp [subBus]; exact congrArg Fin.val h)), Finset.mem_univ _⟩,
    Fin.ext rfl⟩

private lemma sum_erase_refBus {α : Type*} [AddCommMonoid α] {L G : ℕ} (hG : 0 < G)
    (i : Fin (powerDecompSubCount L G)) (f : Fin (L + G) → α) :
    ∑ ℓ ∈ Finset.univ.erase (refBus L G hG), f ℓ =
      f (subBus L G i) + ∑ j ∈ Finset.univ.erase i, f (subBus L G j) := by
  have hsum : ∑ ℓ ∈ Finset.univ.erase (refBus L G hG), f ℓ =
      ∑ j : Fin (powerDecompSubCount L G), f (subBus L G j) :=
    Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.1, lt_of_lt_of_eq (by
        have hne : ℓ ≠ refBus L G hG := (Finset.mem_erase.mp hℓ).1
        have hv : ℓ.1 ≠ L + G - 1 := fun h ↦ hne (Fin.ext (by dsimp [refBus]; exact h)); omega)
      (powerDecompSubCount_def L G).symm⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext hv)
      (fun j _ ↦ ⟨subBus L G j, Finset.mem_erase.mpr
        ⟨subBus_ne_refBus L G hG j, Finset.mem_univ _⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

private lemma elecPower_sub_recast {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (k : Fin (L + G)) :
    MvPolynomial.C (net.electricalPower k δs) - recastElecPowerPoly net δs k =
      -∑ ℓ ∈ Finset.univ.erase k, MvPolynomial.C (net.E k * net.E ℓ * net.Y k ℓ) *
          (recastCosDiffPoly L G (δs k - δs ℓ - net.theta k ℓ) k ℓ -
            MvPolynomial.C (Real.cos (δs k - δs ℓ - net.theta k ℓ))) := by
  rw [PowerNetwork.electricalPower_def, recastElecPowerPoly_def, map_add, map_sum]
  simp only [map_mul, mul_sub, Finset.sum_sub_distrib]; ring

private lemma sum_neg_mul {ι α : Type*} [CommRing α] (s : Finset ι) (c : α) (f : ι → α) :
    ∑ j ∈ s, -c * f j = -(c * ∑ j ∈ s, f j) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rename_subRefGenAccel_add {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (heq : net.IsEquilibrium δs) (i : Fin (powerDecompSubCount L G)) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (subRefGenAccel net δs hG i) +
        ∑ j ∈ Finset.univ.erase i,
          MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
            (-MvPolynomial.C (1 / net.M (refGen G hG)) *
              MvPolynomial.C (net.E (refBus L G hG) * net.E (subBus L G j) *
                net.Y (refBus L G hG) (subBus L G j)) *
              pairDeltaCosDiffFromRef L G i j (δs (refBus L G hG) - δs (subBus L G j) -
                net.theta (refBus L G hG) (subBus L G j))) =
      recastGenAccelPoly net δs hG (refGen G hG) := by
  have href_eq : (⟨L + (refGen G hG).1, by dsimp [refGen]; omega⟩ : Fin (L + G)) =
      refBus L G hG := Fin.ext (by dsimp [refGen, refBus]; omega)
  have heq_ref : net.P_M (refGen G hG) = net.electricalPower (refBus L G hG) δs := by
    have h := heq.2 (refGen G hG); rw [href_eq] at h; linarith
  have hspd : recastSpeedPoly L G hG (refGen G hG) = MvPolynomial.X (refSpeedCoord L G hG) := by
    rw [recastSpeedPoly_def, dite_eq_right (by dsimp [refGen]; omega), refSpeedCoord_def]
  have hω : (MvPolynomial.rename (powerDecompIdx L G hG i)
      (if hiL : i.1 < L then MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_lt hiL]; omega⟩
       else MvPolynomial.X ⟨3, by rw [powerDecompMSub_of_ge hiL]; omega⟩) :
      MvPolynomial (Fin (recastDim L G)) ℝ) = MvPolynomial.X (refSpeedCoord L G hG) := by
    split_ifs with hiL
    · rw [MvPolynomial.rename_X, powerDecompIdx_apply_two_of_lt L G hG hiL]
    · rw [MvPolynomial.rename_X, powerDecompIdx_apply_three L G hG hiL]
  have hdiff := elecPower_sub_recast net δs (refBus L G hG)
  rw [sum_erase_refBus hG i] at hdiff
  rw [recastGenAccelPoly_def, href_eq, heq_ref, hspd,
    show MvPolynomial.C (net.electricalPower (refBus L G hG) δs) -
        recastElecPowerPoly net δs (refBus L G hG) -
        MvPolynomial.C (net.D (refBus L G hG)) * MvPolynomial.X (refSpeedCoord L G hG) =
      -MvPolynomial.C (net.D (refBus L G hG)) * MvPolynomial.X (refSpeedCoord L G hG) +
        (MvPolynomial.C (net.electricalPower (refBus L G hG) δs) -
          recastElecPowerPoly net δs (refBus L G hG)) from by ring, hdiff]
  dsimp [subRefGenAccel]
  simp only [map_mul, map_sub, map_neg, MvPolynomial.rename_C, rename_subCosDiffFromRef,
    rename_pairDeltaCosDiffFromRef, mul_assoc]
  rw [hω, sum_neg_mul]; ring

private lemma rename_subGenAccel_add {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (heq : net.IsEquilibrium δs) (i : Fin (powerDecompSubCount L G))
    (hiL : ¬ i.1 < L) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (subGenAccel net δs hG i hiL) +
        ∑ j ∈ Finset.univ.erase i,
          MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
            (-MvPolynomial.C (1 / net.M (subGen L G i hiL)) *
              MvPolynomial.C (net.E (subBus L G i) * net.E (subBus L G j) *
                net.Y (subBus L G i) (subBus L G j)) *
              pairDeltaCosDiff L G i j (δs (subBus L G i) - δs (subBus L G j) -
                net.theta (subBus L G i) (subBus L G j))) =
      recastGenAccelPoly net δs hG (subGen L G i hiL) := by
  have hbus_eq : (⟨L + (subGen L G i hiL).1, by dsimp [subGen]; have := subCount_lt i; omega⟩ :
      Fin (L + G)) = subBus L G i := Fin.ext (by dsimp [subGen, subBus]; omega)
  have heq_r : net.P_M (subGen L G i hiL) = net.electricalPower (subBus L G i) δs := by
    have h := heq.2 (subGen L G i hiL); rw [hbus_eq] at h; linarith
  have hrlt : (subGen L G i hiL).1 < G - 1 := by
    have := subCount_lt i; dsimp [subGen]; omega
  have hspd : recastSpeedPoly L G hG (subGen L G i hiL) =
      MvPolynomial.X ⟨2 * (L + G - 1) + (i.1 - L),
        lt_of_lt_of_eq (by have := subCount_lt i; omega) (recastDim_def L G).symm⟩ +
      MvPolynomial.X (refSpeedCoord L G hG) := by
    rw [recastSpeedPoly_def, dite_eq_left hrlt, refSpeedCoord_def]; rfl
  have hω : (MvPolynomial.rename (powerDecompIdx L G hG i)
      (MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_ge hiL]; omega⟩ +
        MvPolynomial.X ⟨3, by rw [powerDecompMSub_of_ge hiL]; omega⟩) :
      MvPolynomial (Fin (recastDim L G)) ℝ) =
      MvPolynomial.X ⟨2 * (L + G - 1) + (i.1 - L),
        lt_of_lt_of_eq (by have := subCount_lt i; omega) (recastDim_def L G).symm⟩ +
      MvPolynomial.X (refSpeedCoord L G hG) := by
    rw [map_add, MvPolynomial.rename_X, MvPolynomial.rename_X,
      powerDecompIdx_apply_two_of_ge L G hG hiL, powerDecompIdx_apply_three L G hG hiL]
  have hdiff := elecPower_sub_recast net δs (subBus L G i)
  rw [sum_erase_subBus hG i] at hdiff
  rw [recastGenAccelPoly_def, hbus_eq, heq_r, hspd,
    show MvPolynomial.C (net.electricalPower (subBus L G i) δs) -
        recastElecPowerPoly net δs (subBus L G i) -
        MvPolynomial.C (net.D (subBus L G i)) *
          (MvPolynomial.X ⟨2 * (L + G - 1) + (i.1 - L), _⟩ +
            MvPolynomial.X (refSpeedCoord L G hG)) =
      -MvPolynomial.C (net.D (subBus L G i)) *
          (MvPolynomial.X ⟨2 * (L + G - 1) + (i.1 - L), _⟩ +
            MvPolynomial.X (refSpeedCoord L G hG)) +
        (MvPolynomial.C (net.electricalPower (subBus L G i) δs) -
          recastElecPowerPoly net δs (subBus L G i)) from by ring, hdiff]
  dsimp [subGenAccel]
  simp only [map_mul, map_sub, map_neg, MvPolynomial.rename_C, rename_subCosDiffToRef,
    rename_pairDeltaCosDiff, mul_assoc]
  rw [hω, sum_neg_mul]; ring

private lemma rename_subLoadAngleRate_add {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) (heq : net.IsEquilibrium δs)
    (i : Fin (powerDecompSubCount L G)) (hiL : i.1 < L) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (subLoadAngleRate net δs hG i hiL) +
        ∑ j ∈ Finset.univ.erase i,
          MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
            (-MvPolynomial.C (1 / net.D (subBus L G i)) *
              MvPolynomial.C (net.E (subBus L G i) * net.E (subBus L G j) *
                net.Y (subBus L G i) (subBus L G j)) *
              pairDeltaCosDiff L G i j (δs (subBus L G i) - δs (subBus L G j) -
                net.theta (subBus L G i) (subBus L G j))) =
      recastAngleRatePoly net δs hG i.1 (subCount_lt i) := by
  have hbus_eq : (⟨i.1, by have := subCount_lt i; omega⟩ : Fin (L + G)) = subBus L G i :=
    Fin.ext rfl
  have heq_i : -net.P_D ⟨i.1, hiL⟩ = net.electricalPower (subBus L G i) δs := by
    have h := heq.1 ⟨i.1, hiL⟩; rw [hbus_eq] at h; linarith
  have hω : (MvPolynomial.rename (powerDecompIdx L G hG i)
      (MvPolynomial.X ⟨2, by rw [powerDecompMSub_of_lt hiL]; omega⟩) :
      MvPolynomial (Fin (recastDim L G)) ℝ) = MvPolynomial.X (refSpeedCoord L G hG) := by
    rw [MvPolynomial.rename_X, powerDecompIdx_apply_two_of_lt L G hG hiL]
  have hdiff := elecPower_sub_recast net δs (subBus L G i)
  rw [sum_erase_subBus hG i] at hdiff
  rw [recastAngleRatePoly_def, dite_eq_left hiL, hbus_eq, heq_i, hdiff]
  dsimp [subLoadAngleRate]
  simp only [map_sub, map_mul, map_neg, MvPolynomial.rename_C, rename_subCosDiffToRef,
    rename_pairDeltaCosDiff, mul_assoc]
  rw [hω, refSpeedCoord_def, sum_neg_mul]; ring

/-- **Exact polynomial decomposition identity**: at any network equilibrium `δs` with `0 < G`, the
isolated subsystem dynamics plus `fullInteractionPoly` equals `recastField` identically in the
polynomial ring `MvPolynomial (Fin (recastDim L G)) ℝ`. -/
theorem powerDecomp_exact_poly {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (heq : net.IsEquilibrium δs)
    (i : Fin (powerDecompSubCount L G)) (a : Fin (powerDecompMSub L G i)) :
    MvPolynomial.rename (powerDecompIdx L G hG i) (powerDecompFsub net δs hG i a) +
        fullInteractionPoly (powerDecompIdx L G hG) (powerDecompHpair net δs hG) i a =
      recastField net δs (powerDecompIdx L G hG i a) := by
  have hi_sub := subCount_lt i
  have hne : ∀ j ∈ Finset.univ.erase i, i ≠ j := fun j hj h ↦ (Finset.mem_erase.mp hj).1 h.symm
  have h_inl0 : ∀ j : Fin (powerDecompSubCount L G),
      MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
        (MvPolynomial.X (Sum.inl ⟨0, by have := three_le_powerDecompMSub i; omega⟩)) =
        sinPoly L G (subBus L G i) := fun j ↦ by
    rw [← rename_subSinPoly hG i]; dsimp [subSinPoly]
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X, Sum.elim_inl]
  have h_inl1 : ∀ j : Fin (powerDecompSubCount L G),
      MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
        (1 - MvPolynomial.X (Sum.inl ⟨1, by have := three_le_powerDecompMSub i; omega⟩)) =
        cosPoly L G (subBus L G i) := fun j ↦ by
    rw [← rename_subCosPoly hG i]; dsimp [subCosPoly]
    rw [map_sub, map_one, map_sub, map_one, MvPolynomial.rename_X, MvPolynomial.rename_X,
      Sum.elim_inl]
  rw [fullInteractionPoly_def, powerDecompFsub_def]
  have ha := mSub_lt a
  by_cases hiL : i.1 < L
  · have hRefH : ∀ (a0 : Fin (powerDecompMSub L G i)), a0.1 ≠ 0 → a0.1 ≠ 1 →
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
          (powerDecompIdx L G hG j)) (powerDecompHpair net δs hG i j a0) =
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
          (powerDecompIdx L G hG j)) (-MvPolynomial.C (1 / net.M (refGen G hG)) *
            MvPolynomial.C (net.E (refBus L G hG) * net.E (subBus L G j) *
              net.Y (refBus L G hG) (subBus L G j)) *
            pairDeltaCosDiffFromRef L G i j (δs (refBus L G hG) - δs (subBus L G j) -
              net.theta (refBus L G hG) (subBus L G j))) := fun a0 h0 h1 ↦
      Finset.sum_congr rfl fun j hj ↦ by
        rw [powerDecompHpair_def, ite_eq_right (hne j hj), dite_eq_left hiL,
          ite_eq_right h0, ite_eq_right h1]
    have hLoadH : ∀ (a0 : Fin (powerDecompMSub L G i))
        (c : MvPolynomial (Fin (recastDim L G)) ℝ),
        (∀ j, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
          (powerDecompHpair net δs hG i j a0) =
          if i = j then 0 else c * MvPolynomial.rename
            (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
            (-MvPolynomial.C (1 / net.D (subBus L G i)) * MvPolynomial.C (net.E (subBus L G i) *
              net.E (subBus L G j) * net.Y (subBus L G i) (subBus L G j)) *
              pairDeltaCosDiff L G i j (δs (subBus L G i) - δs (subBus L G j) -
                net.theta (subBus L G i) (subBus L G j)))) →
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
          (powerDecompIdx L G hG j)) (powerDecompHpair net δs hG i j a0) =
          c * ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename
            (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
            (-MvPolynomial.C (1 / net.D (subBus L G i)) * MvPolynomial.C (net.E (subBus L G i) *
              net.E (subBus L G j) * net.Y (subBus L G i) (subBus L G j)) *
              pairDeltaCosDiff L G i j (δs (subBus L G i) - δs (subBus L G j) -
                net.theta (subBus L G i) (subBus L G j))) := fun a0 c hc ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hc j, ite_eq_right (hne j hj)]
    rw [ite_eq_left hiL] at ha; rcases a with ⟨av, _⟩; dsimp only at ha ⊢
    interval_cases av
    · rw [dite_eq_left hiL, ite_eq_left rfl, map_mul, rename_subCosPoly, recastField_def,
        dite_eq_left hG, powerDecompIdx_apply_zero,
        dite_eq_left (by omega : 2 * i.1 < 2 * (L + G - 1)),
        ite_eq_left (by omega : (2 * i.1) % 2 = 0)]
      have hbus : (⟨(2 * i.1) / 2, by omega⟩ : Fin (L + G)) = subBus L G i :=
        Fin.ext (by dsimp [subBus]; omega)
      have hrat : recastAngleRatePoly net δs hG ((2 * i.1) / 2) (by omega) =
          recastAngleRatePoly net δs hG i.1 hi_sub := by congr 1; omega
      rw [hbus, hrat, hLoadH _ _ fun j ↦ by
          by_cases hij : i = j
          · rw [ite_eq_left hij, powerDecompHpair_def, ite_eq_left hij, map_zero]
          · rw [ite_eq_right hij, powerDecompHpair_def, ite_eq_right hij, dite_eq_left hiL,
              ite_eq_left rfl, map_mul, h_inl1 j],
        ← mul_add, rename_subLoadAngleRate_add net δs hG heq i hiL]
    · rw [dite_eq_left hiL, ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl, map_mul,
        rename_subSinPoly, recastField_def, dite_eq_left hG, powerDecompIdx_apply_one,
        dite_eq_left (by omega : 2 * i.1 + 1 < 2 * (L + G - 1)),
        ite_eq_right (by omega : (2 * i.1 + 1) % 2 ≠ 0)]
      have hbus : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin (L + G)) = subBus L G i :=
        Fin.ext (by dsimp [subBus]; omega)
      have hrat : recastAngleRatePoly net δs hG ((2 * i.1 + 1) / 2) (by omega) =
          recastAngleRatePoly net δs hG i.1 hi_sub := by congr 1; omega
      rw [hbus, hrat, hLoadH _ _ fun j ↦ by
          by_cases hij : i = j
          · rw [ite_eq_left hij, powerDecompHpair_def, ite_eq_left hij, map_zero]
          · rw [ite_eq_right hij, powerDecompHpair_def, ite_eq_right hij, dite_eq_left hiL,
              ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl, map_mul, h_inl0 j],
        ← mul_add, rename_subLoadAngleRate_add net δs hG heq i hiL]
    · rw [dite_eq_left hiL, ite_eq_right (by omega : (2 : ℕ) ≠ 0),
        ite_eq_right (by omega : (2 : ℕ) ≠ 1), powerDecompIdx_apply_two_of_lt L G hG hiL,
        recastField_def, dite_eq_left hG, refSpeedCoord_def,
        dite_eq_right (by omega : ¬ 2 * (L + G - 1) + (G - 1) < 2 * (L + G - 1)),
        dite_eq_right (by dsimp; omega),
        hRefH ⟨2, by rw [powerDecompMSub_of_lt hiL]; omega⟩ (by simp) (by simp),
        rename_subRefGenAccel_add net δs hG heq i]; rfl
  · have hZeroH : ∀ (a0 : Fin (powerDecompMSub L G i)), (a0.1 = 0 ∨ a0.1 = 1) →
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
          (powerDecompIdx L G hG j)) (powerDecompHpair net δs hG i j a0) = 0 := fun a0 h01 ↦
      Finset.sum_eq_zero fun j hj ↦ by
        rw [powerDecompHpair_def, ite_eq_right (hne j hj), dite_eq_right hiL]
        rcases h01 with h0 | h1
        · rw [ite_eq_left h0, map_zero]
        · rw [ite_eq_right (by omega : a0.1 ≠ 0), ite_eq_left h1, map_zero]
    have hRefH : ∀ (a0 : Fin (powerDecompMSub L G i)), a0.1 ≠ 0 → a0.1 ≠ 1 → a0.1 ≠ 2 →
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
          (powerDecompIdx L G hG j)) (powerDecompHpair net δs hG i j a0) =
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
          (powerDecompIdx L G hG j)) (-MvPolynomial.C (1 / net.M (refGen G hG)) *
            MvPolynomial.C (net.E (refBus L G hG) * net.E (subBus L G j) *
              net.Y (refBus L G hG) (subBus L G j)) *
            pairDeltaCosDiffFromRef L G i j (δs (refBus L G hG) - δs (subBus L G j) -
              net.theta (refBus L G hG) (subBus L G j))) := fun a0 h0 h1 h2 ↦
      Finset.sum_congr rfl fun j hj ↦ by
        rw [powerDecompHpair_def, ite_eq_right (hne j hj), dite_eq_right hiL,
          ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    rw [ite_eq_right hiL] at ha; rcases a with ⟨av, _⟩; dsimp only at ha ⊢
    interval_cases av
    · rw [dite_eq_right hiL, ite_eq_left rfl, map_mul, rename_subCosPoly, MvPolynomial.rename_X,
        powerDecompIdx_apply_two_of_ge L G hG hiL, recastField_def, dite_eq_left hG,
        powerDecompIdx_apply_zero, dite_eq_left (by omega : 2 * i.1 < 2 * (L + G - 1)),
        ite_eq_left (by omega : (2 * i.1) % 2 = 0), hZeroH _ (Or.inl rfl), add_zero]
      have hbus : (⟨(2 * i.1) / 2, by omega⟩ : Fin (L + G)) = subBus L G i :=
        Fin.ext (by dsimp [subBus]; omega)
      have hrat : recastAngleRatePoly net δs hG ((2 * i.1) / 2) (by omega) =
          recastAngleRatePoly net δs hG i.1 hi_sub := by congr 1; omega
      rw [hbus, hrat, recastAngleRatePoly_def, dite_eq_right hiL]
    · rw [dite_eq_right hiL, ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl, map_mul,
        rename_subSinPoly, MvPolynomial.rename_X, powerDecompIdx_apply_two_of_ge L G hG hiL,
        recastField_def, dite_eq_left hG, powerDecompIdx_apply_one,
        dite_eq_left (by omega : 2 * i.1 + 1 < 2 * (L + G - 1)),
        ite_eq_right (by omega : (2 * i.1 + 1) % 2 ≠ 0), hZeroH _ (Or.inr rfl), add_zero]
      have hbus : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin (L + G)) = subBus L G i :=
        Fin.ext (by dsimp [subBus]; omega)
      have hrat : recastAngleRatePoly net δs hG ((2 * i.1 + 1) / 2) (by omega) =
          recastAngleRatePoly net δs hG i.1 hi_sub := by congr 1; omega
      rw [hbus, hrat, recastAngleRatePoly_def, dite_eq_right hiL]
    · rw [dite_eq_right hiL, ite_eq_right (by omega : (2 : ℕ) ≠ 0),
        ite_eq_right (by omega : (2 : ℕ) ≠ 1), ite_eq_left rfl, map_sub,
        powerDecompIdx_apply_two_of_ge L G hG hiL, recastField_def, dite_eq_left hG,
        dite_eq_right (by omega : ¬ 2 * (L + G - 1) + (i.1 - L) < 2 * (L + G - 1))]
      have hr : (⟨2 * (L + G - 1) + (i.1 - L) - 2 * (L + G - 1), by omega⟩ : Fin G) =
          subGen L G i hiL := Fin.ext (by dsimp [subGen]; omega)
      have hrlt : (⟨2 * (L + G - 1) + (i.1 - L) - 2 * (L + G - 1), by omega⟩ : Fin G).1 <
          G - 1 := by dsimp; omega
      rw [dite_eq_left hrlt, hr]
      have hH : ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
            (powerDecompIdx L G hG j)) (powerDecompHpair net δs hG i j
            ⟨2, by have := three_le_powerDecompMSub i; omega⟩) =
          ∑ j ∈ Finset.univ.erase i, (MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i)
            (powerDecompIdx L G hG j)) (-MvPolynomial.C (1 / net.M (subGen L G i hiL)) *
              MvPolynomial.C (net.E (subBus L G i) * net.E (subBus L G j) *
                net.Y (subBus L G i) (subBus L G j)) *
              pairDeltaCosDiff L G i j (δs (subBus L G i) - δs (subBus L G j) -
                net.theta (subBus L G i) (subBus L G j))) -
          MvPolynomial.rename (Sum.elim (powerDecompIdx L G hG i) (powerDecompIdx L G hG j))
            (-MvPolynomial.C (1 / net.M (refGen G hG)) * MvPolynomial.C (net.E (refBus L G hG) *
              net.E (subBus L G j) * net.Y (refBus L G hG) (subBus L G j)) *
              pairDeltaCosDiffFromRef L G i j (δs (refBus L G hG) - δs (subBus L G j) -
                net.theta (refBus L G hG) (subBus L G j)))) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [powerDecompHpair_def, ite_eq_right (hne j hj), dite_eq_right hiL,
            ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_right (by omega : (2 : ℕ) ≠ 1),
            ite_eq_left rfl, map_sub]
      rw [hH, Finset.sum_sub_distrib, (refGen_def G hG).symm,
        ← rename_subGenAccel_add net δs hG heq i hiL,
        ← rename_subRefGenAccel_add net δs hG heq i]; ring
    · rw [dite_eq_right hiL, ite_eq_right (by omega : (3 : ℕ) ≠ 0),
        ite_eq_right (by omega : (3 : ℕ) ≠ 1), ite_eq_right (by omega : (3 : ℕ) ≠ 2),
        powerDecompIdx_apply_three L G hG hiL, recastField_def, dite_eq_left hG,
        refSpeedCoord_def,
        dite_eq_right (by omega : ¬ 2 * (L + G - 1) + (G - 1) < 2 * (L + G - 1)),
        dite_eq_right (by dsimp; omega),
        hRefH ⟨3, by rw [powerDecompMSub_of_ge hiL]; omega⟩ (by simp) (by simp) (by simp),
        rename_subRefGenAccel_add net δs hG heq i]; rfl

/-- Pointwise evaluation form of `powerDecomp_exact_poly` matching the decomposition hypothesis of
the vector Lyapunov stability theorems. -/
theorem powerDecomp_hdecomp {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) (heq : net.IsEquilibrium δs) :
    ∀ z ∈ daeManifold (recastConstraints L G),
      ∀ (i : Fin (powerDecompSubCount L G)) (a : Fin (powerDecompMSub L G i)),
        MvPolynomial.eval z.ofLp
            (MvPolynomial.rename (powerDecompIdx L G hG i) (powerDecompFsub net δs hG i a) +
              fullInteractionPoly (powerDecompIdx L G hG) (powerDecompHpair net δs hG) i a) =
          MvPolynomial.eval z.ofLp (recastField net δs (powerDecompIdx L G hG i a)) :=
  fun z _ i a ↦ congrArg (MvPolynomial.eval z.ofLp) (powerDecomp_exact_poly net δs hG heq i a)

/-- When both transfer admittances `Y_{ij}` and `Y_{ref,j}` vanish, the pairwise interaction
`powerDecompHpair net δs hG i j` is identically zero. -/
theorem powerDecompHpair_eq_zero_of_Y_eq_zero {L G : ℕ} (net : PowerNetwork L G)
    (δs : Fin (L + G) → ℝ) (hG : 0 < G) {i j : Fin (powerDecompSubCount L G)}
    (hY1 : net.Y (subBus L G i) (subBus L G j) = 0)
    (hY2 : net.Y (refBus L G hG) (subBus L G j) = 0)
    (a : Fin (powerDecompMSub L G i)) :
    powerDecompHpair net δs hG i j a = 0 := by
  rw [powerDecompHpair_def]; dsimp only; rw [hY1, hY2]
  simp only [mul_zero, map_zero, zero_mul, sub_zero]
  split_ifs <;> simp

/-- **Neighbor-set sparsity bound**: subsystem `j` belongs to `nbrSet (powerDecompHpair net δs hG)
i` only if `j = i`, `Y_{ij} ≠ 0`, or `Y_{ref,j} ≠ 0`. -/
theorem powerDecomp_nbrSet_subset {L G : ℕ} (net : PowerNetwork L G) (δs : Fin (L + G) → ℝ)
    (hG : 0 < G) {i j : Fin (powerDecompSubCount L G)}
    (hj : j ∈ nbrSet (powerDecompHpair net δs hG) i) :
    j = i ∨ net.Y (subBus L G i) (subBus L G j) ≠ 0 ∨
      net.Y (refBus L G hG) (subBus L G j) ≠ 0 := by
  rw [mem_nbrSet_iff] at hj
  rcases hj with rfl | ⟨_, _, a, ha⟩
  · exact Or.inl rfl
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨_, hY1, hY2⟩
    exact ha (by rw [powerDecompHpair_eq_zero_of_Y_eq_zero net δs hG hY1 hY2 a, map_zero])

end ExactSplitting

/-! ## 3. WSCC 9-Bus Overlapping Instantiation and Controller Eq. (30) -/

section WSCC9BusDecomp

/-- The WSCC 9-bus network (`L = 6, G = 3`) decomposes into `8` overlapping subsystems. -/
theorem wscc9BusSubCount : powerDecompSubCount 6 3 = 8 := rfl

/-- Overlapping subsystem coordinate embeddings for the WSCC 9-bus network. -/
def wscc9BusIdx (i : Fin (powerDecompSubCount 6 3)) :
    Fin (powerDecompMSub 6 3 i) ↪ Fin (recastDim 6 3) := powerDecompIdx 6 3 (by decide) i

/-- Defining equality for `wscc9BusIdx`. -/
theorem wscc9BusIdx_def (i : Fin (powerDecompSubCount 6 3)) :
    wscc9BusIdx i = powerDecompIdx 6 3 (by decide) i := rfl

/-- Isolated subsystem vector fields `F_i` for the WSCC 9-bus overlapping decomposition. -/
noncomputable def wscc9BusFsub (i : Fin (powerDecompSubCount 6 3)) :
    Fin (powerDecompMSub 6 3 i) → MvPolynomial (Fin (powerDecompMSub 6 3 i)) ℝ :=
  powerDecompFsub wscc9BusNetwork wscc9BusEqAngles (by decide) i

/-- Defining equality for `wscc9BusFsub`. -/
theorem wscc9BusFsub_def (i : Fin (powerDecompSubCount 6 3)) :
    wscc9BusFsub i = powerDecompFsub wscc9BusNetwork wscc9BusEqAngles (by decide) i := rfl

/-- Subsystem algebraic equality constraints `G_i` for the WSCC 9-bus overlapping
decomposition. -/
noncomputable def wscc9BusGsub (i : Fin (powerDecompSubCount 6 3)) :
    Fin (powerDecompPSub 6 3 i) → MvPolynomial (Fin (powerDecompMSub 6 3 i)) ℝ :=
  powerDecompGsub 6 3 i

/-- Defining equality for `wscc9BusGsub`. -/
theorem wscc9BusGsub_def (i : Fin (powerDecompSubCount 6 3)) :
    wscc9BusGsub i = powerDecompGsub 6 3 i := rfl

/-- Pairwise interaction polynomials `H_{ij}` for the WSCC 9-bus overlapping decomposition. -/
noncomputable def wscc9BusHpair (i j : Fin (powerDecompSubCount 6 3)) :
    Fin (powerDecompMSub 6 3 i) →
      MvPolynomial (Fin (powerDecompMSub 6 3 i) ⊕ Fin (powerDecompMSub 6 3 j)) ℝ :=
  powerDecompHpair wscc9BusNetwork wscc9BusEqAngles (by decide) i j

/-- Defining equality for `wscc9BusHpair`. -/
theorem wscc9BusHpair_def (i j : Fin (powerDecompSubCount 6 3)) :
    wscc9BusHpair i j = powerDecompHpair wscc9BusNetwork wscc9BusEqAngles (by decide) i j := rfl

/-- Origin equilibrium for each WSCC 9-bus isolated subsystem `wscc9BusFsub i`. -/
theorem wscc9BusFsub_zero (i : Fin (powerDecompSubCount 6 3)) : evalVec (wscc9BusFsub i) 0 = 0 :=
  powerDecompFsub_zero wscc9BusNetwork wscc9BusEqAngles (by decide) i

/-- Origin constraint satisfaction for each WSCC 9-bus subsystem constraint `wscc9BusGsub i`. -/
theorem wscc9BusGsub_zero (i : Fin (powerDecompSubCount 6 3)) : evalVec (wscc9BusGsub i) 0 = 0 :=
  powerDecompGsub_zero 6 3 i

/-- Every WSCC 9-bus pairwise interaction polynomial vanishes at `(0, 0)`. -/
theorem wscc9BusHpair_eval_zero (i j : Fin (powerDecompSubCount 6 3))
    (a : Fin (powerDecompMSub 6 3 i)) : MvPolynomial.eval 0 (wscc9BusHpair i j a) = 0 :=
  powerDecompHpair_eval_zero wscc9BusNetwork wscc9BusEqAngles (by decide) i j a

/-- Joint surjectivity of `wscc9BusIdx` onto the 19-dimensional recasted WSCC 9-bus state
space. -/
theorem wscc9BusIdx_surjective (a : Fin (recastDim 6 3)) :
    ∃ (i : Fin (powerDecompSubCount 6 3)) (b : Fin (powerDecompMSub 6 3 i)),
      wscc9BusIdx i b = a := powerDecompIdx_surjective (by decide) (by decide) a

/-- Constraint-manifold equivalence for the WSCC 9-bus overlapping decomposition. -/
theorem wscc9Bus_daeManifold_iff (z : EuclideanSpace ℝ (Fin (recastDim 6 3))) :
    z ∈ daeManifold (recastConstraints 6 3) ↔
      ∀ i : Fin (powerDecompSubCount 6 3),
        subProj (wscc9BusIdx i) z ∈ daeManifold (wscc9BusGsub i) :=
  powerDecomp_daeManifold_iff (by decide) z

/-- Exact overlapping decomposition identity for the recasted WSCC 9-bus polynomial vector
field. -/
theorem wscc9Bus_hdecomp :
    ∀ z ∈ daeManifold (recastConstraints 6 3),
      ∀ (i : Fin (powerDecompSubCount 6 3)) (a : Fin (powerDecompMSub 6 3 i)),
        MvPolynomial.eval z.ofLp (MvPolynomial.rename (wscc9BusIdx i) (wscc9BusFsub i a) +
            fullInteractionPoly wscc9BusIdx wscc9BusHpair i a) =
          MvPolynomial.eval z.ofLp (recastField wscc9BusNetwork wscc9BusEqAngles
            (wscc9BusIdx i a)) :=
  powerDecomp_hdecomp wscc9BusNetwork wscc9BusEqAngles (by decide) wscc9Bus_isEquilibrium

private lemma wscc9Bus_Y_val (i j : Fin 9) :
    wscc9BusNetwork.Y i j =
      if (i.1 = 0 ∧ j.1 = 6) ∨ (i.1 = 6 ∧ j.1 = 0) ∨ (i.1 = 3 ∧ j.1 = 7) ∨
         (i.1 = 7 ∧ j.1 = 3) ∨ (i.1 = 5 ∧ j.1 = 8) ∨ (i.1 = 8 ∧ j.1 = 5) then 2
      else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 3) ∨
         (i.1 = 3 ∧ j.1 = 1) ∨ (i.1 = 3 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 3) ∨
         (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) ∨ (i.1 = 5 ∧ j.1 = 2) ∨
         (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 2) then 1 else 0 := rfl

private lemma wscc9Bus_E_val (i : Fin 9) : wscc9BusNetwork.E i = 1 := rfl
private lemma wscc9Bus_M_one : wscc9BusNetwork.M ⟨1, by decide⟩ = 3 / 5 := rfl
private lemma wscc9Bus_M_two : wscc9BusNetwork.M ⟨2, by decide⟩ = 12 / 5 := rfl
private lemma wscc9Bus_eqAngles_three : wscc9BusEqAngles ⟨3, by decide⟩ = Real.pi / 2 := rfl
private lemma wscc9Bus_eqAngles_five : wscc9BusEqAngles ⟨5, by decide⟩ = 2 * Real.pi / 3 := rfl
private lemma wscc9Bus_eqAngles_seven : wscc9BusEqAngles ⟨7, by decide⟩ = 5 * Real.pi / 6 := rfl
private lemma wscc9Bus_eqAngles_eight : wscc9BusEqAngles ⟨8, by decide⟩ = Real.pi := rfl
private lemma wscc9Bus_theta_seven_three :
    wscc9BusNetwork.theta ⟨7, by decide⟩ ⟨3, by decide⟩ = 2 * Real.pi / 3 := rfl
private lemma wscc9Bus_theta_eight_five :
    wscc9BusNetwork.theta ⟨8, by decide⟩ ⟨5, by decide⟩ = 2 * Real.pi / 3 := rfl

private lemma wscc9Bus_sub7_nbrSet_subset {j : Fin (powerDecompSubCount 6 3)}
    (hj : j ∈ nbrSet wscc9BusHpair ⟨7, by decide⟩) :
    j = ⟨3, by decide⟩ ∨ j = ⟨5, by decide⟩ ∨ j = ⟨7, by decide⟩ := by
  rcases powerDecomp_nbrSet_subset wscc9BusNetwork wscc9BusEqAngles (by decide) hj with
      rfl | hY | hY
  · exact Or.inr (Or.inr rfl)
  · rw [subBus_def, subBus_def, wscc9Bus_Y_val] at hY
    have hjv := subCount_lt j; rcases j with ⟨jv, _⟩; dsimp at hjv hY ⊢
    interval_cases jv <;> simp_all
  · rw [refBus_def, subBus_def, wscc9Bus_Y_val] at hY
    have hjv := subCount_lt j; rcases j with ⟨jv, _⟩; dsimp at hjv hY ⊢
    interval_cases jv <;> simp_all

/-- Subsystem `1` is not a neighbor of generator-2 subsystem `7` in the WSCC 9-bus network. -/
theorem wscc9Bus_sub7_not_mem_nbrSet_one :
    ⟨1, by decide⟩ ∉ nbrSet wscc9BusHpair ⟨7, by decide⟩ := fun hj ↦ by
  rcases wscc9Bus_sub7_nbrSet_subset hj with h | h | h <;>
    exact absurd (congrArg Fin.val h) (by decide)

/-- Subsystem `6` is not a neighbor of generator-2 subsystem `7` in the WSCC 9-bus network. -/
theorem wscc9Bus_sub7_not_mem_nbrSet_six :
    ⟨6, by decide⟩ ∉ nbrSet wscc9BusHpair ⟨7, by decide⟩ := fun hj ↦ by
  rcases wscc9Bus_sub7_nbrSet_subset hj with h | h | h <;>
    exact absurd (congrArg Fin.val h) (by decide)

/-- Subsystem `3` (the load bus directly attached to generator 2) is a neighbor of subsystem
`7`. -/
theorem wscc9Bus_sub7_mem_nbrSet_three :
    ⟨3, by decide⟩ ∈ nbrSet wscc9BusHpair ⟨7, by decide⟩ := by
  rw [mem_nbrSet_iff]
  refine Or.inr ⟨(EuclideanSpace.equiv _ ℝ).symm ![0, 1, 0, 0], 0,
    ⟨2, by rw [powerDecompMSub_def]; decide⟩, ?_⟩
  rw [wscc9BusHpair_def, powerDecompHpair_def, ite_eq_right (by decide),
    dite_eq_right (by decide : ¬ (7 : ℕ) < 6), ite_eq_right (by decide : (2 : ℕ) ≠ 0),
    ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl]
  have hY73 : wscc9BusNetwork.Y (subBus 6 3 ⟨7, by decide⟩) (subBus 6 3 ⟨3, by decide⟩) = 2 := by
    rw [subBus_def, subBus_def, wscc9Bus_Y_val]; norm_num
  have hY83 : wscc9BusNetwork.Y (refBus 6 3 (by decide)) (subBus 6 3 ⟨3, by decide⟩) = 0 := by
    rw [refBus_def, subBus_def, wscc9Bus_Y_val]; norm_num
  have hα : wscc9BusEqAngles (subBus 6 3 ⟨7, by decide⟩) -
      wscc9BusEqAngles (subBus 6 3 ⟨3, by decide⟩) -
      wscc9BusNetwork.theta (subBus 6 3 ⟨7, by decide⟩) (subBus 6 3 ⟨3, by decide⟩) =
      -(Real.pi / 3) := by
    rw [subBus_def, subBus_def]
    change wscc9BusEqAngles ⟨7, by decide⟩ - wscc9BusEqAngles ⟨3, by decide⟩ -
      wscc9BusNetwork.theta ⟨7, by decide⟩ ⟨3, by decide⟩ = -(Real.pi / 3)
    rw [wscc9Bus_eqAngles_seven, wscc9Bus_eqAngles_three, wscc9Bus_theta_seven_three]; ring
  have hM1 : wscc9BusNetwork.M (subGen 6 3 ⟨7, by decide⟩ (by decide)) = 3 / 5 := by
    rw [subGen_def]; exact wscc9Bus_M_one
  dsimp [pairDeltaCosDiff, pairDeltaCosDiffFromRef]
  simp only [map_sub, map_add, map_mul, map_neg, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hY73, hY83, wscc9Bus_E_val, hM1, hα]
  change -((1 : ℝ) / (3 / 5)) * (1 * 1 * 2) *
      (Real.cos (-(Real.pi / 3)) * ((1 - (1 : ℝ)) * (1 - 0) + 0 * 0 - 1) -
        Real.sin (-(Real.pi / 3)) * (0 * (1 - 0) - (1 - 1) * 0)) - _ ≠ 0
  rw [Real.cos_neg, Real.cos_pi_div_three]; norm_num

/-- Subsystem `5` (the load bus attached to the reference generator) is a neighbor of subsystem
`7` via the shared reference-speed dynamics. -/
theorem wscc9Bus_sub7_mem_nbrSet_five :
    ⟨5, by decide⟩ ∈ nbrSet wscc9BusHpair ⟨7, by decide⟩ := by
  rw [mem_nbrSet_iff]
  refine Or.inr ⟨0, (EuclideanSpace.equiv _ ℝ).symm ![0, 1, 0],
    ⟨3, by rw [powerDecompMSub_def]; decide⟩, ?_⟩
  rw [wscc9BusHpair_def, powerDecompHpair_def, ite_eq_right (by decide),
    dite_eq_right (by decide : ¬ (7 : ℕ) < 6), ite_eq_right (by decide : (3 : ℕ) ≠ 0),
    ite_eq_right (by decide : (3 : ℕ) ≠ 1), ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
  have hY85 : wscc9BusNetwork.Y (refBus 6 3 (by decide)) (subBus 6 3 ⟨5, by decide⟩) = 2 := by
    rw [refBus_def, subBus_def, wscc9Bus_Y_val]; norm_num
  have hα : wscc9BusEqAngles (refBus 6 3 (by decide)) -
      wscc9BusEqAngles (subBus 6 3 ⟨5, by decide⟩) -
      wscc9BusNetwork.theta (refBus 6 3 (by decide)) (subBus 6 3 ⟨5, by decide⟩) =
      -(Real.pi / 3) := by
    rw [refBus_def, subBus_def]
    change wscc9BusEqAngles ⟨8, by decide⟩ - wscc9BusEqAngles ⟨5, by decide⟩ -
      wscc9BusNetwork.theta ⟨8, by decide⟩ ⟨5, by decide⟩ = -(Real.pi / 3)
    rw [wscc9Bus_eqAngles_eight, wscc9Bus_eqAngles_five, wscc9Bus_theta_eight_five]; ring
  have hM2 : wscc9BusNetwork.M (refGen 3 (by decide)) = 12 / 5 := by
    rw [refGen_def]; exact wscc9Bus_M_two
  dsimp [pairDeltaCosDiffFromRef]
  simp only [map_sub, map_add, map_mul, map_neg, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Sum.elim_inr, hY85, wscc9Bus_E_val, hM2, hα]
  change -((1 : ℝ) / (12 / 5)) * (1 * 1 * 2) *
      (Real.cos (-(Real.pi / 3)) * ((1 - (1 : ℝ)) - 1) + Real.sin (-(Real.pi / 3)) * 0) ≠ 0
  rw [Real.cos_neg, Real.cos_pi_div_three]; norm_num

/-- Exact neighbor set `{3, 5, 7}` of subsystem `7` in the WSCC 9-bus overlapping
decomposition. -/
theorem wscc9Bus_sub7_nbrSet_eq :
    nbrSet wscc9BusHpair ⟨7, by decide⟩ = {⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩} := by
  ext j; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨wscc9Bus_sub7_nbrSet_subset, fun hj ↦ ?_⟩
  rcases hj with rfl | rfl | rfl
  · exact wscc9Bus_sub7_mem_nbrSet_three
  · exact wscc9Bus_sub7_mem_nbrSet_five
  · exact mem_nbrSet_self wscc9BusHpair ⟨7, by decide⟩

/-- Local polynomial state-feedback controller `\mathcal{U}_7^0` in subsystem `7` coordinates
`(sin δ_{2,1}, 1 - cos δ_{2,1}, ω_{2,1}, ω_1)` for the WSCC 9-bus generator-2 subsystem. -/
noncomputable def wscc9Bus_U70 (a : Fin (powerDecompMSub 6 3 ⟨7, by decide⟩)) :
    MvPolynomial (Fin (powerDecompMSub 6 3 ⟨7, by decide⟩)) ℝ :=
  if a.1 = 2 then
    -MvPolynomial.C (714 / 10) * MvPolynomial.X ⟨0, by rw [powerDecompMSub_def]; decide⟩ -
      MvPolynomial.C (51 / 10) * MvPolynomial.X ⟨1, by rw [powerDecompMSub_def]; decide⟩ -
      MvPolynomial.C (384 / 10) * MvPolynomial.X ⟨2, by rw [powerDecompMSub_def]; decide⟩ -
      MvPolynomial.C (18 / 10) * MvPolynomial.X ⟨3, by rw [powerDecompMSub_def]; decide⟩
  else 0

/-- Defining equality for `wscc9Bus_U70`. -/
theorem wscc9Bus_U70_def (a : Fin (powerDecompMSub 6 3 ⟨7, by decide⟩)) :
    wscc9Bus_U70 a = if a.1 = 2 then
      -MvPolynomial.C (714 / 10) * MvPolynomial.X ⟨0, by rw [powerDecompMSub_def]; decide⟩ -
        MvPolynomial.C (51 / 10) * MvPolynomial.X ⟨1, by rw [powerDecompMSub_def]; decide⟩ -
        MvPolynomial.C (384 / 10) * MvPolynomial.X ⟨2, by rw [powerDecompMSub_def]; decide⟩ -
        MvPolynomial.C (18 / 10) * MvPolynomial.X ⟨3, by rw [powerDecompMSub_def]; decide⟩
      else 0 := rfl

/-- Coordinate `2` of `wscc9Bus_U70` gives the feedback law on generator-2 speed. -/
theorem wscc9Bus_U70_apply_two :
    wscc9Bus_U70 ⟨2, by rw [powerDecompMSub_def]; decide⟩ =
      -MvPolynomial.C (714 / 10) * MvPolynomial.X ⟨0, by rw [powerDecompMSub_def]; decide⟩ -
        MvPolynomial.C (51 / 10) * MvPolynomial.X ⟨1, by rw [powerDecompMSub_def]; decide⟩ -
        MvPolynomial.C (384 / 10) * MvPolynomial.X ⟨2, by rw [powerDecompMSub_def]; decide⟩ -
        MvPolynomial.C (18 / 10) * MvPolynomial.X ⟨3, by rw [powerDecompMSub_def]; decide⟩ := by
  rw [wscc9Bus_U70_def, ite_eq_left rfl]

/-- Coordinates other than `2` of `wscc9Bus_U70` vanish identically. -/
theorem wscc9Bus_U70_apply_ne {a : Fin (powerDecompMSub 6 3 ⟨7, by decide⟩)} (ha : a.1 ≠ 2) :
    wscc9Bus_U70 a = 0 := by rw [wscc9Bus_U70_def, ite_eq_right ha]

/-- `wscc9Bus_U70` vanishes at the origin `0`. -/
theorem wscc9Bus_U70_zero : evalVec wscc9Bus_U70 0 = 0 := by
  rw [evalVec_eq_zero_iff]; intro a; rw [wscc9Bus_U70_def]
  split_ifs
  · simp only [map_sub, map_mul, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X]; norm_num
  · exact map_zero _

private lemma recastMap_ofLp_eq {L G : ℕ} (x : EuclideanSpace ℝ (Fin (relCoordDim L G)))
    (k : Fin (recastDim L G)) :
    (recastMap x).ofLp k = if _ : k.1 < 2 * (L + G - 1) then
        if k.1 % 2 = 0 then
          Real.sin (x.ofLp ⟨k.1 / 2, lt_of_lt_of_eq (by omega) (relCoordDim_def L G).symm⟩)
        else
          1 - Real.cos (x.ofLp ⟨k.1 / 2, lt_of_lt_of_eq (by omega) (relCoordDim_def L G).symm⟩)
      else x.ofLp ⟨(L + G - 1) + (k.1 - 2 * (L + G - 1)),
          lt_of_lt_of_eq (by have := recastDim_lt k; omega) (relCoordDim_def L G).symm⟩ := rfl

/-- Evaluating coordinate `2` of `wscc9Bus_U70` along `subProj (wscc9BusIdx 7) (recastMap x)`
recovers `5.1 cos δ_{2,1} - 38.4 ω_{2,1} - 1.8 ω_1 - 71.4 sin δ_{2,1} - 5.1`. -/
theorem wscc9Bus_U70_eval_recastMap (x : EuclideanSpace ℝ (Fin (relCoordDim 6 3))) :
    MvPolynomial.eval (subProj (wscc9BusIdx ⟨7, by decide⟩) (recastMap x)).ofLp
        (wscc9Bus_U70 ⟨2, by rw [powerDecompMSub_def]; decide⟩) =
      5.1 * Real.cos (x.ofLp ⟨7, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩) -
        38.4 * x.ofLp ⟨9, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩ -
        1.8 * x.ofLp ⟨10, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩ -
        71.4 * Real.sin (x.ofLp ⟨7, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩) -
        5.1 := by
  rw [wscc9Bus_U70_apply_two]
  simp only [map_sub, map_mul, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X, subProj_ofLp,
    wscc9BusIdx_def]
  have h0 : (recastMap x).ofLp (powerDecompIdx 6 3 (by decide) ⟨7, by decide⟩
      ⟨0, by rw [powerDecompMSub_def]; decide⟩) =
      Real.sin (x.ofLp ⟨7, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩) := by
    rw [powerDecompIdx_apply_zero, recastMap_ofLp_eq, dite_eq_left (by decide),
      ite_eq_left (by decide)]; rfl
  have h1 : (recastMap x).ofLp (powerDecompIdx 6 3 (by decide) ⟨7, by decide⟩
      ⟨1, by rw [powerDecompMSub_def]; decide⟩) =
      1 - Real.cos (x.ofLp ⟨7, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩) := by
    rw [powerDecompIdx_apply_one, recastMap_ofLp_eq, dite_eq_left (by decide),
      ite_eq_right (by decide)]; rfl
  have h2 : (recastMap x).ofLp (powerDecompIdx 6 3 (by decide) ⟨7, by decide⟩
      ⟨2, by rw [powerDecompMSub_def]; decide⟩) =
      x.ofLp ⟨9, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩ := by
    rw [powerDecompIdx_apply_two_of_ge 6 3 (by decide) (by decide), recastMap_ofLp_eq,
      dite_eq_right (by decide)]; rfl
  have h3 : (recastMap x).ofLp (powerDecompIdx 6 3 (by decide) ⟨7, by decide⟩
      ⟨3, by rw [powerDecompMSub_def]; decide⟩) =
      x.ofLp ⟨10, lt_of_lt_of_eq (by decide) (relCoordDim_def 6 3).symm⟩ := by
    rw [powerDecompIdx_apply_three 6 3 (by decide) (by decide), refSpeedCoord_def,
      recastMap_ofLp_eq, dite_eq_right (by decide)]; rfl
  rw [h0, h1, h2, h3]; norm_num; ring

/-- `wscc9Bus_U70` individually preserves the subsystem algebraic constraint `wscc9BusGsub 7`. -/
theorem wscc9Bus_U70_tangent_ctrl :
    polyLieDeriv wscc9Bus_U70
      (wscc9BusGsub ⟨7, by decide⟩ ⟨0, by rw [powerDecompPSub_def]; decide⟩) = 0 := by
  let a2 : Fin (powerDecompMSub 6 3 ⟨7, by decide⟩) := ⟨2, by rw [powerDecompMSub_def]; decide⟩
  have hc2 : (2 : MvPolynomial (Fin (powerDecompMSub 6 3 ⟨7, by decide⟩)) ℝ) =
      MvPolynomial.C 2 := (map_ofNat (MvPolynomial.C : ℝ →+* _) 2).symm
  have hp2 : MvPolynomial.pderiv a2
      (wscc9BusGsub ⟨7, by decide⟩ ⟨0, by rw [powerDecompPSub_def]; decide⟩) = 0 := by
    rw [wscc9BusGsub_def, powerDecompGsub_def, map_sub, map_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_pow, hc2, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X_of_ne (by decide), MvPolynomial.pderiv_X_of_ne (by decide)]; simp
  rw [polyLieDeriv_def]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a = a2
  · subst ha; rw [hp2, zero_mul]
  · rw [wscc9Bus_U70_apply_ne (fun h ↦ ha (Fin.ext h)), mul_zero]

/-- The controlled isolated subsystem dynamics `wscc9BusFsub 7 + wscc9Bus_U70` is tangent to the
subsystem algebraic constraint `wscc9BusGsub 7`. -/
theorem wscc9Bus_U70_tangent_sub :
    polyLieDeriv
      (fun a : Fin (powerDecompMSub 6 3 ⟨7, by decide⟩) ↦
        wscc9BusFsub ⟨7, by decide⟩ a + wscc9Bus_U70 a)
      (wscc9BusGsub ⟨7, by decide⟩ ⟨0, by rw [powerDecompPSub_def]; decide⟩) = 0 := by
  rw [@polyLieDeriv_def (powerDecompMSub 6 3 ⟨7, by decide⟩)]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 := powerDecomp_tangent_sub wscc9BusNetwork wscc9BusEqAngles (by decide) ⟨7, by decide⟩
  have h2 := wscc9Bus_U70_tangent_ctrl
  rw [@polyLieDeriv_def (powerDecompMSub 6 3 ⟨7, by decide⟩)] at h1 h2
  rw [← wscc9BusFsub_def, ← wscc9BusGsub_def] at h1; rw [h1, h2, add_zero]

/-- Controlled full WSCC 9-bus polynomial vector field obtained by injecting `wscc9Bus_U70`
into coordinate `wscc9BusIdx 7 2` (the relative generator-2 speed coordinate `17`). -/
noncomputable def wscc9BusFullCtrl7 (k : Fin (recastDim 6 3)) :
    MvPolynomial (Fin (recastDim 6 3)) ℝ :=
  recastField wscc9BusNetwork wscc9BusEqAngles k +
    if k = wscc9BusIdx ⟨7, by decide⟩ ⟨2, by rw [powerDecompMSub_def]; decide⟩ then
      MvPolynomial.rename (wscc9BusIdx ⟨7, by decide⟩)
        (wscc9Bus_U70 ⟨2, by rw [powerDecompMSub_def]; decide⟩) else 0

/-- Defining equality for `wscc9BusFullCtrl7`. -/
theorem wscc9BusFullCtrl7_def (k : Fin (recastDim 6 3)) :
    wscc9BusFullCtrl7 k = recastField wscc9BusNetwork wscc9BusEqAngles k +
      if k = wscc9BusIdx ⟨7, by decide⟩ ⟨2, by rw [powerDecompMSub_def]; decide⟩ then
        MvPolynomial.rename (wscc9BusIdx ⟨7, by decide⟩)
          (wscc9Bus_U70 ⟨2, by rw [powerDecompMSub_def]; decide⟩) else 0 := rfl

/-- The controlled full WSCC 9-bus vector field vanishes at the origin `0`. -/
theorem wscc9BusFullCtrl7_zero : evalVec wscc9BusFullCtrl7 0 = 0 := by
  rw [evalVec_eq_zero_iff]; intro k
  have hrec := recastField_zero wscc9BusNetwork wscc9Bus_isEquilibrium k
  rw [wscc9BusFullCtrl7_def, map_add, show (0 : EuclideanSpace ℝ (Fin (recastDim 6 3))).ofLp = 0
    from rfl, hrec, zero_add]
  split_ifs
  · rw [MvPolynomial.eval_rename]
    exact (evalVec_eq_zero_iff _ _).mp wscc9Bus_U70_zero _
  · exact map_zero _

/-- Coordinate `wscc9BusIdx 7 2` equals `17` in `Fin (recastDim 6 3)`. -/
theorem wscc9BusIdx_seven_two_eq :
    (wscc9BusIdx ⟨7, by decide⟩ ⟨2, by rw [powerDecompMSub_def]; decide⟩).1 = 17 := by
  rw [wscc9BusIdx_def, powerDecompIdx_apply_two_of_ge 6 3 (by decide) (by decide)]; rfl

/-- The controlled full WSCC 9-bus vector field remains tangent to every recasted algebraic
constraint `recastConstraints 6 3 k`. -/
theorem wscc9Bus_U70_tangent_full (k : Fin (recastConstrDim 6 3)) :
    polyLieDeriv wscc9BusFullCtrl7 (recastConstraints 6 3 k) = 0 := by
  let ctrlIdx := wscc9BusIdx ⟨7, by decide⟩ ⟨2, by rw [powerDecompMSub_def]; decide⟩
  have hctrl_val : ctrlIdx.1 = 17 := wscc9BusIdx_seven_two_eq
  have hk_lt : 2 * k.1 < 17 ∧ 2 * k.1 + 1 < 17 := by have hk := recastConstrDim_lt k; omega
  have hne0 : (⟨2 * k.1, lt_of_lt_of_eq (by omega) (recastDim_def 6 3).symm⟩ :
      Fin (recastDim 6 3)) ≠ ctrlIdx := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
  have hne1 : (⟨2 * k.1 + 1, lt_of_lt_of_eq (by omega) (recastDim_def 6 3).symm⟩ :
      Fin (recastDim 6 3)) ≠ ctrlIdx := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
  have hc2 : (2 : MvPolynomial (Fin (recastDim 6 3)) ℝ) = MvPolynomial.C 2 :=
    (map_ofNat (MvPolynomial.C : ℝ →+* _) 2).symm
  have hp_ctrl : MvPolynomial.pderiv ctrlIdx (recastConstraints 6 3 k) = 0 := by
    rw [recastConstraints_def, map_sub, map_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_pow, hc2, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X_of_ne hne0, MvPolynomial.pderiv_X_of_ne hne1]; simp
  rw [polyLieDeriv_def]; simp_rw [wscc9BusFullCtrl7_def, mul_add, Finset.sum_add_distrib]
  have hterm : (∑ j : Fin (recastDim 6 3), MvPolynomial.pderiv j (recastConstraints 6 3 k) *
      if j = ctrlIdx then MvPolynomial.rename (wscc9BusIdx ⟨7, by decide⟩)
        (wscc9Bus_U70 ⟨2, by rw [powerDecompMSub_def]; decide⟩) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j = ctrlIdx
      · subst hj; rw [ite_eq_left rfl, hp_ctrl, zero_mul]
      · rw [ite_eq_right hj, mul_zero]
  rw [recastConstraints_tangent wscc9BusNetwork wscc9BusEqAngles k, hterm, add_zero]

/-- On every subsystem `i`, `wscc9BusFullCtrl7` restricts cleanly to `wscc9BusFsub i + (if i = 7
then wscc9Bus_U70 else 0)` plus the unmodified pairwise interaction `wscc9BusHpair`. -/
theorem wscc9BusFullCtrl7_hdecomp :
    ∀ z ∈ daeManifold (recastConstraints 6 3),
      ∀ (i : Fin (powerDecompSubCount 6 3)) (a : Fin (powerDecompMSub 6 3 i)),
        MvPolynomial.eval z.ofLp (MvPolynomial.rename (wscc9BusIdx i)
              (wscc9BusFsub i a +
                if hi : i = ⟨7, by decide⟩ then hi.symm ▸ wscc9Bus_U70 (hi ▸ a) else 0) +
            fullInteractionPoly wscc9BusIdx wscc9BusHpair i a) =
          MvPolynomial.eval z.ofLp (wscc9BusFullCtrl7 (wscc9BusIdx i a)) := by
  intro z hz i a
  have hbase := wscc9Bus_hdecomp z hz i a
  have heq_ctrl : MvPolynomial.rename (wscc9BusIdx i)
      (if hi : i = ⟨7, by decide⟩ then hi.symm ▸ wscc9Bus_U70 (hi ▸ a) else 0) =
      if wscc9BusIdx i a = wscc9BusIdx ⟨7, by decide⟩ ⟨2, by rw [powerDecompMSub_def]; decide⟩ then
        MvPolynomial.rename (wscc9BusIdx ⟨7, by decide⟩)
          (wscc9Bus_U70 ⟨2, by rw [powerDecompMSub_def]; decide⟩) else 0 := by
    by_cases hi : i = ⟨7, by decide⟩
    · subst hi; rw [dite_eq_left rfl]
      by_cases ha2 : a.1 = 2
      · have haeq : a = ⟨2, by rw [powerDecompMSub_def]; decide⟩ := Fin.ext ha2
        subst haeq; rw [ite_eq_left rfl]
      · have hne : wscc9BusIdx ⟨7, by decide⟩ a ≠
            wscc9BusIdx ⟨7, by decide⟩ ⟨2, by rw [powerDecompMSub_def]; decide⟩ :=
          fun h ↦ ha2 (congrArg Fin.val ((wscc9BusIdx ⟨7, by decide⟩).injective h))
        rw [ite_eq_right hne, wscc9Bus_U70_apply_ne ha2, map_zero]
    · rw [dite_eq_right hi, map_zero]
      have hne : wscc9BusIdx i a ≠
          wscc9BusIdx ⟨7, by decide⟩ ⟨2, by rw [powerDecompMSub_def]; decide⟩ := fun h ↦ by
        have hv : (wscc9BusIdx i a).1 = 17 := (congrArg Fin.val h).trans wscc9BusIdx_seven_two_eq
        rw [wscc9BusIdx_def, powerDecompIdx_def] at hv
        have hi2 := subCount_lt i; have ha2 := mSub_lt a
        have hine : i.1 ≠ 7 := fun h7 ↦ hi (Fin.ext h7); split_ifs at hv ha2 <;> omega
      rw [ite_eq_right hne]
  rw [wscc9BusFullCtrl7_def, map_add (MvPolynomial.eval z.ofLp) (recastField _ _ _), ← hbase,
    map_add, map_add, map_add, map_add, heq_ctrl]; ring

end WSCC9BusDecomp

end Papers.arxiv_1503_07541
