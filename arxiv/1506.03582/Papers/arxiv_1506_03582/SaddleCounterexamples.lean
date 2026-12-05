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

public import Papers.arxiv_1506_03582.Counterexamples
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Saddle Counterexamples: Single-Site vs. Multi-Site Coercivity

This module constructs two explicit lattice interaction potentials on `Λ = ℤ` witnessing
Discrepancy 1B (Proposition 8, `paper5.tex:604–627`; see `README.md` `## Formalization Notes`)
under standard Lean axioms:

1. **Ferromagnetic saddle at `β = 0`** (`saddleFerroPotential`, `shiftFoliation 0`): satisfies
   `IsFerromagnetic`, `IsFerromagneticTransitive`, `IsCoerciveInteraction`,
   `IsFiniteRangeInteraction` of range `2`, and `IsSummableInteraction` with respect to
   `shiftFoliation`, and `shiftFoliation 0 = 0` is an equilibrium. Yet on `S = {0, 1}` at
   `β = 0`, `energyDiff` equals `-t ^ 2` along `t • δ₀` and `+s ^ 2` along `s • (δ₀ + δ₁)`, so
   the set of `energyDiff` values is neither bounded below nor bounded above and admits neither a
   minimizer nor a maximizer.
2. **Full-foliation saddle for every `β : ℝ`** (`saddleFoliationPotential`, `shiftFoliation`):
   perturbing `harmonicFKPotential` by a difference-based quadratic form on `Finset.Icc (-1) 2`,
   all of `IsStrictFoliation` (`(A1)–(A4)` and `(A2)'`), `IsFerromagneticTransitive`,
   `IsCoerciveInteraction`, `IsFiniteRangeInteraction` of range `4`, and `IsSummableInteraction`
   hold simultaneously at every leaf `β : ℝ`. Yet on `S = {0, 1}`, for every `β : ℝ`,
   `energyDiff` equals `-(3 / 2) * t ^ 2` along `t • δ₀` and `+s ^ 2` along `s • (δ₀ + δ₁)`, so
   `energyDiff` is neither bounded below nor bounded above and admits neither a minimizer nor a
   maximizer. (Only `IsFerromagnetic` fails on `Finset.Icc (-1) 2`, consistent with the main
   foliation ground-state theorem.)
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set

section SaddleFerroModel

private theorem support_smul_diag_zero_one_subset (s : ℝ) :
    Function.support (s • (kroneckerDelta (0 : ℤ) + kroneckerDelta 1)) ⊆
      (({0, 1} : Finset ℤ) : Set ℤ) := by
  intro k hk
  by_contra hnot
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hnot
  exact hk (by simp [kroneckerDelta_int, hnot.1, hnot.2])

/-- Ferromagnetic interaction potential on `ℤ` that is single-site coercive everywhere yet
admits a quadratic saddle on `{0, 1}`: `(w k) ^ 2` on singletons `{k}`, `-3 * w 0 * w 1` on
`{0, 1}`, `-(1 / 4) * w k * w (k + 1)` on `{k, k + 1}` for `k ≠ 0`, and `0` on all other
clusters. -/
noncomputable def saddleFerroPotential : InteractionPotential ℤ :=
  fun B w ↦
    if h : B.Nonempty then
      if B.card = 1 then
        (w ⟨B.min' h, Finset.min'_mem B h⟩) ^ 2
      else if heq : B = {B.min' h, B.min' h + 1} then
        (if B.min' h = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) *
          w ⟨B.min' h, Finset.min'_mem B h⟩ *
          w ⟨B.min' h + 1, (Finset.ext_iff.mp heq (B.min' h + 1)).mpr
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      else 0
    else 0

theorem saddleFerroPotential_def (B : Finset ℤ) (w : B → ℝ) :
    saddleFerroPotential B w =
      if h : B.Nonempty then
        if B.card = 1 then
          (w ⟨B.min' h, Finset.min'_mem B h⟩) ^ 2
        else if heq : B = {B.min' h, B.min' h + 1} then
          (if B.min' h = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) *
            w ⟨B.min' h, Finset.min'_mem B h⟩ *
            w ⟨B.min' h + 1, (Finset.ext_iff.mp heq (B.min' h + 1)).mpr
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        else 0
      else 0 := by rfl

/-- Evaluation of `saddleFerroPotential` on a singleton cluster `{k}`. -/
theorem saddleFerroPotential_singleton (k : ℤ) (w : ({k} : Finset ℤ) → ℝ) :
    saddleFerroPotential {k} w = (w ⟨k, Finset.mem_singleton_self k⟩) ^ 2 := by
  have hne : ({k} : Finset ℤ).Nonempty := ⟨k, Finset.mem_singleton_self k⟩
  have hcard : ({k} : Finset ℤ).card = 1 := Finset.card_singleton k
  rw [saddleFerroPotential_def, dite_eq_left hne, ite_eq_left_iff.mpr fun h ↦ absurd hcard h]
  have hmin : ({k} : Finset ℤ).min' hne = k := by simp
  rw [finset_val_congr w hmin (Finset.min'_mem _ hne) (Finset.mem_singleton_self k)]

private theorem saddleFerroPotential_pair (k : ℤ) (w : ({k, k + 1} : Finset ℤ) → ℝ) :
    saddleFerroPotential {k, k + 1} w =
      (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) *
        w ⟨k, Finset.mem_insert_self k {k + 1}⟩ *
        w ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (k + 1))⟩ := by
  have hne : ({k, k + 1} : Finset ℤ).Nonempty := ⟨k, Finset.mem_insert_self _ _⟩
  have hcard : ({k, k + 1} : Finset ℤ).card ≠ 1 := by
    rw [Finset.card_pair (by omega)]; decide
  have hmin : ({k, k + 1} : Finset ℤ).min' hne = k := min'_pair_int k hne
  have heq : ({k, k + 1} : Finset ℤ) =
      {({k, k + 1} : Finset ℤ).min' hne, ({k, k + 1} : Finset ℤ).min' hne + 1} := by
    rw [hmin]
  rw [saddleFerroPotential_def, dite_eq_left hne, ite_eq_right_iff.mpr fun h ↦ absurd h hcard,
    dite_eq_left heq]
  rw [finset_val_congr w hmin (Finset.min'_mem _ hne) (Finset.mem_insert_self k {k + 1}),
    finset_val_congr w (congrArg (· + 1) hmin) _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self (k + 1))), hmin]

/-- Evaluation of `saddleFerroPotential` on `{0, 1}`. -/
theorem saddleFerroPotential_pair_zero (w : ({0, 1} : Finset ℤ) → ℝ) :
    saddleFerroPotential {0, 1} w =
      -3 * w ⟨0, Finset.mem_insert_self 0 {1}⟩ *
        w ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)⟩ := by
  have hne : ({0, 1} : Finset ℤ).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hcard : ({0, 1} : Finset ℤ).card ≠ 1 := by decide
  have hmin : ({0, 1} : Finset ℤ).min' hne = 0 := by
    rw [Finset.min'_eq_iff]
    exact ⟨Finset.mem_insert_self 0 {1}, fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega⟩
  have heq : ({0, 1} : Finset ℤ) =
      {({0, 1} : Finset ℤ).min' hne, ({0, 1} : Finset ℤ).min' hne + 1} := by
    rw [hmin]; norm_num
  rw [saddleFerroPotential_def, dite_eq_left hne, ite_eq_right_iff.mpr fun h ↦ absurd h hcard,
    dite_eq_left heq]
  rw [finset_val_congr w hmin (Finset.min'_mem _ hne) (Finset.mem_insert_self 0 {1}),
    finset_val_congr w (by rw [hmin]; norm_num : ({0, 1} : Finset ℤ).min' hne + 1 = 1) _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)), hmin]
  simp only [↓reduceIte]

/-- Evaluation of `saddleFerroPotential` on `{k, k + 1}` for `k ≠ 0`. -/
theorem saddleFerroPotential_pair_ne {k : ℤ} (hk : k ≠ 0) (w : ({k, k + 1} : Finset ℤ) → ℝ) :
    saddleFerroPotential {k, k + 1} w =
      -(1 / 4 : ℝ) * w ⟨k, Finset.mem_insert_self k {k + 1}⟩ *
        w ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (k + 1))⟩ := by
  rw [saddleFerroPotential_pair, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- Clusters other than singletons `{k}` and nearest-neighbor pairs `{k, k + 1}` have zero
interaction energy under `saddleFerroPotential`. -/
theorem saddleFerroPotential_eq_zero_of_ne {B : Finset ℤ}
    (h1 : ∀ k : ℤ, B ≠ {k}) (h2 : ∀ k : ℤ, B ≠ {k, k + 1}) :
    saddleFerroPotential B = 0 := by
  ext w; rw [saddleFerroPotential_def]
  by_cases hne : B.Nonempty
  · rw [dite_eq_left hne]
    have hcard : B.card ≠ 1 := fun hc ↦ by
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
      exact h1 k hk
    have heq : B ≠ {B.min' hne, B.min' hne + 1} := h2 _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard, dite_eq_right heq]; rfl
  · rw [dite_eq_right hne]; rfl

private theorem sitePartialDeriv_saddleFerro_singleton (k : ℤ) (u : ℤ → ℝ) :
    sitePartialDeriv saddleFerroPotential {k} k u = 2 * u k := by
  rw [sitePartialDeriv_def]
  have hfn : (fun t : ℝ ↦ saddleFerroPotential {k}
        (({k} : Finset ℤ).restrict (u + t • kroneckerDelta k))) =
      fun t : ℝ ↦ (u k + t) ^ 2 := by
    ext t; rw [saddleFerroPotential_singleton]; simp [Finset.restrict]
  rw [hfn, deriv_sq_add]

private theorem sitePartialDeriv_saddleFerro_pair_left (k : ℤ) (u : ℤ → ℝ) :
    sitePartialDeriv saddleFerroPotential {k, k + 1} k u =
      (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u (k + 1) := by
  rw [sitePartialDeriv_def]
  have hfn : (fun t : ℝ ↦ saddleFerroPotential {k, k + 1}
        (({k, k + 1} : Finset ℤ).restrict (u + t • kroneckerDelta k))) =
      fun t : ℝ ↦ (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u k * u (k + 1) +
        ((if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u (k + 1)) * t := by
    ext t; rw [saddleFerroPotential_pair]
    simp [Finset.restrict, kroneckerDelta_int, show k + 1 ≠ k by omega]
    split_ifs <;> ring
  rw [hfn, deriv_affine]

private theorem sitePartialDeriv_saddleFerro_pair_right (k : ℤ) (u : ℤ → ℝ) :
    sitePartialDeriv saddleFerroPotential {k, k + 1} (k + 1) u =
      (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u k := by
  rw [sitePartialDeriv_def]
  have hfn : (fun t : ℝ ↦ saddleFerroPotential {k, k + 1}
        (({k, k + 1} : Finset ℤ).restrict (u + t • kroneckerDelta (k + 1)))) =
      fun t : ℝ ↦ (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u k * u (k + 1) +
        ((if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u k) * t := by
    ext t; rw [saddleFerroPotential_pair]
    simp [Finset.restrict, kroneckerDelta_int, show k ≠ k + 1 by omega]
    split_ifs <;> ring
  rw [hfn, deriv_affine]

private theorem siteSecondPartialDeriv_saddleFerro_singleton (k p q : ℤ) (u : ℤ → ℝ) :
    siteSecondPartialDeriv saddleFerroPotential {k} p q u =
      if p = k then 2 * kroneckerDelta q k else 0 := by
  by_cases hpk : p = k
  · subst hpk; rw [siteSecondPartialDeriv_def]; simp only [↓reduceIte]
    have hfn : (fun s : ℝ ↦ sitePartialDeriv saddleFerroPotential {p} p
        (u + s • kroneckerDelta q)) = fun s : ℝ ↦ 2 * u p + (2 * kroneckerDelta q p) * s := by
      ext s; rw [sitePartialDeriv_saddleFerro_singleton]; simp; ring
    rw [hfn, deriv_affine]
  · rw [siteSecondPartialDeriv_eq_zero_of_notMem_left _ (by simp [hpk])]
    simp only [hpk, ↓reduceIte]

private theorem siteSecondPartialDeriv_saddleFerro_pair (k p q : ℤ) (u : ℤ → ℝ) :
    siteSecondPartialDeriv saddleFerroPotential {k, k + 1} p q u =
      if p = k then (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * kroneckerDelta q (k + 1)
      else if p = k + 1 then (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * kroneckerDelta q k
      else 0 := by
  by_cases hpk : p = k
  · subst hpk; rw [siteSecondPartialDeriv_def]; simp only [↓reduceIte]
    have hfn : (fun s : ℝ ↦ sitePartialDeriv saddleFerroPotential {p, p + 1} p
        (u + s • kroneckerDelta q)) =
        fun s : ℝ ↦ (if p = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u (p + 1) +
          ((if p = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * kroneckerDelta q (p + 1)) * s := by
      ext s; rw [sitePartialDeriv_saddleFerro_pair_left]; simp
      split_ifs <;> ring
    rw [hfn, deriv_affine]
  · by_cases hp1 : p = k + 1
    · subst hp1; rw [siteSecondPartialDeriv_def]; simp only [hpk, ↓reduceIte]
      have hfn : (fun s : ℝ ↦ sitePartialDeriv saddleFerroPotential {k, k + 1} (k + 1)
          (u + s • kroneckerDelta q)) =
          fun s : ℝ ↦ (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u k +
            ((if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * kroneckerDelta q k) * s := by
        ext s; rw [sitePartialDeriv_saddleFerro_pair_right]; simp
        split_ifs <;> ring
      rw [hfn, deriv_affine]
    · have hpnot : p ∉ ({k, k + 1} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [siteSecondPartialDeriv_eq_zero_of_notMem_left _ hpnot]
      simp only [hpk, hp1, ↓reduceIte]

/-- `saddleFerroPotential` is `C²` and ferromagnetic (`∂_p ∂_q H_B ≤ 0` for `p ≠ q`). -/
theorem isFerromagnetic_saddleFerroPotential : IsFerromagnetic saddleFerroPotential where
  contDiff B := by
    by_cases h1 : ∃ k : ℤ, B = {k}
    · obtain ⟨k, rfl⟩ := h1
      have hfn : saddleFerroPotential {k} = fun w : ({k} : Finset ℤ) → ℝ ↦
          (w ⟨k, Finset.mem_singleton_self k⟩) ^ 2 := by
        ext w; exact saddleFerroPotential_singleton k w
      rw [hfn]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({k} : Finset ℤ) ↦ ℝ)
        ⟨k, Finset.mem_singleton_self k⟩).contDiff (n := 2)).pow 2
    · by_cases h2 : ∃ k : ℤ, B = {k, k + 1}
      · obtain ⟨k, rfl⟩ := h2
        have hfn : saddleFerroPotential {k, k + 1} = fun w : ({k, k + 1} : Finset ℤ) → ℝ ↦
            (if k = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) *
              w ⟨k, Finset.mem_insert_self _ _⟩ *
              w ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ := by
          ext w; exact saddleFerroPotential_pair k w
        rw [hfn]
        have hL := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({k, k + 1} : Finset ℤ) ↦ ℝ)
          ⟨k, Finset.mem_insert_self _ _⟩).contDiff (n := 2)
        have hR := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({k, k + 1} : Finset ℤ) ↦ ℝ)
          ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).contDiff (n := 2)
        exact (contDiff_const.mul hL).mul hR
      · push Not at h1 h2
        rw [saddleFerroPotential_eq_zero_of_ne h1 h2]; exact contDiff_const
  secondPartial_nonpos B p q u hpq := by
    by_cases h1 : ∃ k : ℤ, B = {k}
    · obtain ⟨k, rfl⟩ := h1
      rw [siteSecondPartialDeriv_saddleFerro_singleton, kroneckerDelta_int]
      split_ifs <;> first | exact False.elim (hpq (by omega)) | norm_num
    · by_cases h2 : ∃ k : ℤ, B = {k, k + 1}
      · obtain ⟨k, rfl⟩ := h2
        rw [siteSecondPartialDeriv_saddleFerro_pair, kroneckerDelta_int, kroneckerDelta_int]
        split_ifs <;> norm_num
      · push Not at h1 h2
        rw [siteSecondPartialDeriv_eq_zero_of_cluster_zero
          (saddleFerroPotential_eq_zero_of_ne h1 h2)]

/-- `saddleFerroPotential` is ferromagnetically transitive with respect to `shiftFoliation`. -/
theorem isFerromagneticTransitive_saddleFerroPotential :
    IsFerromagneticTransitive saddleFerroPotential shiftFoliation := by
  refine isFerromagneticTransitive_of_adj_int saddleFerroPotential shiftFoliation
    (fun k ↦ {k, k + 1}) (fun k ↦ Finset.mem_insert_self _ _)
    (fun k ↦ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (fun k w ↦ ?_) (fun k w ↦ ?_)
  · rw [siteSecondPartialDeriv_saddleFerro_pair]
    simp only [↓reduceIte, kroneckerDelta_self, mul_one]
    split_ifs <;> norm_num
  · rw [siteSecondPartialDeriv_saddleFerro_pair]
    simp only [show k + 1 ≠ k by omega, ↓reduceIte, kroneckerDelta_int]
    split_ifs <;> norm_num

private theorem saddleFerro_singleSite_sum (u : ℤ → ℝ) {S : Set ℤ} {i : ℤ} (hi : i ∈ S)
    (t : ℝ) :
    (Summable fun B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} ↦
      saddleFerroPotential B.1 (B.1.restrict (u + t • kroneckerDelta i)) -
        saddleFerroPotential B.1 (B.1.restrict u)) ∧
    (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty},
      (saddleFerroPotential B.1 (B.1.restrict (u + t • kroneckerDelta i)) -
        saddleFerroPotential B.1 (B.1.restrict u))) =
      1 * t ^ 2 +
        (2 * u i +
          (if i - 1 = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u (i - 1) +
          (if i = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * u (i + 1)) * t + 0 := by
  let f : Finset ℤ → ℝ := fun B ↦
    saddleFerroPotential B (B.restrict (u + t • kroneckerDelta i)) -
      saddleFerroPotential B (B.restrict u)
  let F : Finset (Finset ℤ) := {({i} : Finset ℤ), {i - 1, i - 1 + 1}, {i, i + 1}}
  have hSupp : ∀ B : Finset ℤ, f B ≠ 0 → ((B : Set ℤ) ∩ S).Nonempty ∧ B ∈ F := by
    intro B hne
    have hiB : i ∈ B := by
      by_contra hnot
      exact hne (by dsimp [f]; rw [restrict_add_smul_kroneckerDelta_of_notMem hnot, sub_self])
    by_cases h1 : ∃ k : ℤ, B = {k}
    · obtain ⟨k, rfl⟩ := h1
      have hki : k = i := (Finset.mem_singleton.mp hiB).symm
      subst hki
      exact ⟨⟨k, hiB, hi⟩, Finset.mem_insert_self _ _⟩
    · have h2 : ∃ k : ℤ, B = {k, k + 1} := by
        by_contra hnot; push Not at h1 hnot
        exact hne (by simp [f, saddleFerroPotential_eq_zero_of_ne h1 hnot])
      obtain ⟨k, rfl⟩ := h2
      refine ⟨⟨i, hiB, hi⟩, Finset.mem_insert_of_mem ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiB
      rcases hiB with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [show k + 1 - 1 = k by omega]
        exact Finset.mem_insert_self _ _
  refine ⟨summable_inter_of_finset (f := f) F hSupp, ?_⟩
  change (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty}, f B.1) = _
  rw [tsum_inter_eq_sum (f := f) F hSupp]
  have hn1 :
      ({i} : Finset ℤ) ∉ ({({i - 1, i - 1 + 1} : Finset ℤ), {i, i + 1}} : Finset (Finset ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at hc; omega
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (by omega)] at hc; omega
  have hn2 : ({i - 1, i - 1 + 1} : Finset ℤ) ≠ {i, i + 1} := fun h ↦ by
    have := pair_int_inj h; omega
  dsimp only [F]
  rw [Finset.sum_insert hn1, Finset.sum_pair hn2]
  dsimp only [f]
  rw [saddleFerroPotential_singleton, saddleFerroPotential_singleton,
    saddleFerroPotential_pair (i - 1), saddleFerroPotential_pair (i - 1),
    saddleFerroPotential_pair i, saddleFerroPotential_pair i]
  simp only [Finset.restrict, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kroneckerDelta_int,
    show i - 1 ≠ i by omega, show i - 1 + 1 = i by omega, show i + 1 ≠ i by omega,
    ↓reduceIte, mul_zero, mul_one, add_zero]
  ring

/-- `saddleFerroPotential` satisfies single-site coercivity (Eq. (12)) with
respect to `shiftFoliation`. -/
theorem isCoerciveInteraction_saddleFerroPotential :
    IsCoerciveInteraction saddleFerroPotential shiftFoliation := by
  rw [isCoerciveInteraction_iff]
  intro β φ _ i hi
  refine ⟨fun t ↦ (saddleFerro_singleSite_sum (shiftFoliation β + φ) hi t).1, ?_⟩
  have heq : (fun t : ℝ ↦
      ∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty},
        (saddleFerroPotential B.1 (B.1.restrict (shiftFoliation β + φ + t • kroneckerDelta i)) -
          saddleFerroPotential B.1 (B.1.restrict (shiftFoliation β + φ)))) =
      fun t : ℝ ↦ 1 * t ^ 2 +
        (2 * (shiftFoliation β + φ) i +
          (if i - 1 = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * (shiftFoliation β + φ) (i - 1) +
          (if i = 0 then (-3 : ℝ) else -(1 / 4 : ℝ)) * (shiftFoliation β + φ) (i + 1)) * t +
          0 := by
    ext t; exact (saddleFerro_singleSite_sum (shiftFoliation β + φ) hi t).2
  rw [heq]
  exact tendsto_quad_cocompact one_pos _ _

/-- `saddleFerroPotential` has finite range `2`. -/
theorem isFiniteRangeInteraction_saddleFerroPotential :
    IsFiniteRangeInteraction saddleFerroPotential 2 := by
  rw [isFiniteRangeInteraction_iff]
  intro B hdiam
  refine saddleFerroPotential_eq_zero_of_ne (fun k hB ↦ ?_) (fun k hB ↦ ?_)
  · subst hB; simp at hdiam; linarith
  · subst hB; linarith [diam_pair_int_le_one k]

/-- `saddleFerroPotential` satisfies `IsSummableInteraction` with respect to `shiftFoliation`. -/
theorem isSummableInteraction_saddleFerroPotential :
    IsSummableInteraction saddleFerroPotential shiftFoliation :=
  isSummableInteraction_of_finiteRange hasFiniteMetricBalls_int shiftFoliation
    isFiniteRangeInteraction_saddleFerroPotential

/-- `shiftFoliation 0 = 0` is an equilibrium configuration of `saddleFerroPotential`. -/
theorem isEquilibrium_saddleFerroPotential_zero :
    IsEquilibrium saddleFerroPotential (shiftFoliation 0) :=
  isEquilibrium_iff.mpr fun i ↦ by
    have hzero : ∀ B : Finset ℤ,
        sitePartialDeriv saddleFerroPotential B i (shiftFoliation 0) = 0 := by
      intro B
      by_cases h1 : ∃ k : ℤ, B = {k}
      · obtain ⟨k, rfl⟩ := h1
        by_cases hik : i = k
        · subst hik; rw [sitePartialDeriv_saddleFerro_singleton]; simp
        · exact sitePartialDeriv_eq_zero_of_notMem _ (by simp [hik]) _
      · by_cases h2 : ∃ k : ℤ, B = {k, k + 1}
        · obtain ⟨k, rfl⟩ := h2
          by_cases hik : i = k
          · subst hik; rw [sitePartialDeriv_saddleFerro_pair_left]; simp
          · by_cases hi1 : i = k + 1
            · subst hi1; rw [sitePartialDeriv_saddleFerro_pair_right]; simp
            · exact sitePartialDeriv_eq_zero_of_notMem _ (by simp [hik, hi1]) _
        · push Not at h1 h2
          exact sitePartialDeriv_eq_zero_of_cluster_zero
            (saddleFerroPotential_eq_zero_of_ne h1 h2) i _
    rw [summableEulerLagrange_iff, eulerLagrangeOp_def]
    simp_rw [hzero]
    exact ⟨summable_zero, tsum_zero⟩

private theorem saddleFerro_shift_zero (B : Finset ℤ) :
    saddleFerroPotential B (B.restrict (shiftFoliation 0)) = 0 := by
  by_cases h1 : ∃ k : ℤ, B = {k}
  · obtain ⟨k, rfl⟩ := h1; rw [saddleFerroPotential_singleton]; simp
  · by_cases h2 : ∃ k : ℤ, B = {k, k + 1}
    · obtain ⟨k, rfl⟩ := h2; rw [saddleFerroPotential_pair]; simp
    · push Not at h1 h2; simp [saddleFerroPotential_eq_zero_of_ne h1 h2]

private theorem energyDiff_saddleFerro_twoSites {φ : ℤ → ℝ}
    (hsupp : Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ)) :
    energyDiff saddleFerroPotential φ (shiftFoliation 0) (({0, 1} : Finset ℤ) : Set ℤ) =
      -(φ 0 ^ 2 + φ 1 ^ 2 - 3 * φ 0 * φ 1) := by
  let F : Finset (Finset ℤ) := {({0} : Finset ℤ), {1}, {0, 1}}
  let f : Finset ℤ → ℝ := fun B ↦
    saddleFerroPotential B (B.restrict (shiftFoliation 0)) -
      saddleFerroPotential B (B.restrict (shiftFoliation 0 + φ))
  have hφ_zero : ∀ q : ℤ, q ≠ 0 → q ≠ 1 → φ q = 0 := by
    intro q h0 h1
    by_contra hne
    have hmem := hsupp hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl <;> contradiction
  have hSupp : ∀ B : Finset ℤ, f B ≠ 0 →
      ((B : Set ℤ) ∩ (({0, 1} : Finset ℤ) : Set ℤ)).Nonempty ∧ B ∈ F := by
    intro B hne
    have hne' : saddleFerroPotential B (B.restrict (shiftFoliation 0 + φ)) ≠ 0 := by
      dsimp [f] at hne; rw [saddleFerro_shift_zero, zero_sub] at hne; simpa using hne
    by_cases h1 : ∃ k : ℤ, B = {k}
    · obtain ⟨k, rfl⟩ := h1
      have hkS : k = 0 ∨ k = 1 := by
        by_contra hnot; push Not at hnot
        apply hne'; rw [saddleFerroPotential_singleton]
        simp [Finset.restrict, hφ_zero k hnot.1 hnot.2]
      rcases hkS with rfl | rfl
      · exact ⟨⟨0, Finset.mem_coe.mpr (Finset.mem_singleton_self 0),
          Finset.mem_coe.mpr (Finset.mem_insert_self 0 {1})⟩, Finset.mem_insert_self _ _⟩
      · exact ⟨⟨1, Finset.mem_coe.mpr (Finset.mem_singleton_self 1),
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))⟩,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    · have h2 : ∃ k : ℤ, B = {k, k + 1} := by
        by_contra hnot; push Not at h1 hnot
        exact hne' (by simp [saddleFerroPotential_eq_zero_of_ne h1 hnot])
      obtain ⟨k, rfl⟩ := h2
      have hk0 : k = 0 := by
        by_contra hkn
        apply hne'; rw [saddleFerroPotential_pair_ne hkn]
        by_cases hk1 : k = 1
        · subst hk1; simp [Finset.restrict, hφ_zero 2 (by omega) (by omega)]
        · simp [Finset.restrict, hφ_zero k hkn hk1]
      subst hk0
      rw [show ({0, 0 + 1} : Finset ℤ) = {0, 1} by norm_num]
      exact ⟨⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self 0 {1}),
        Finset.mem_coe.mpr (Finset.mem_insert_self 0 {1})⟩,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  rw [energyDiff_def]
  change (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ (({0, 1} : Finset ℤ) : Set ℤ)).Nonempty},
    f B.1) = _
  rw [tsum_inter_eq_sum (f := f) F hSupp]
  have hn1 : ({0} : Finset ℤ) ∉ ({({1} : Finset ℤ), {0, 1}} : Finset (Finset ℤ)) := by decide
  have hn2 : ({1} : Finset ℤ) ≠ {0, 1} := by decide
  dsimp only [F]
  rw [Finset.sum_insert hn1, Finset.sum_pair hn2]
  dsimp only [f]
  rw [saddleFerro_shift_zero, saddleFerro_shift_zero, saddleFerro_shift_zero,
    saddleFerroPotential_singleton, saddleFerroPotential_singleton,
    saddleFerroPotential_pair_zero]
  simp only [Finset.restrict, Pi.add_apply, shiftFoliation_apply, zero_add, zero_sub]
  ring

/-- Along coordinate-axis perturbations `t • δ₀`, `saddleFerroPotential` on `S = {0, 1}` at
`β = 0` has `energyDiff = -t ^ 2`. -/
theorem energyDiff_saddleFerro_axis (t : ℝ) :
    energyDiff saddleFerroPotential (t • kroneckerDelta (0 : ℤ)) (shiftFoliation 0)
      (({0, 1} : Finset ℤ) : Set ℤ) = -t ^ 2 := by
  rw [energyDiff_saddleFerro_twoSites (support_smul_kroneckerDelta_subset t 0 _
    (Finset.mem_coe.mpr (Finset.mem_insert_self 0 {1})))]
  simp [kroneckerDelta_int]

/-- Along diagonal perturbations `s • (δ₀ + δ₁)`, `saddleFerroPotential` on `S = {0, 1}` at
`β = 0` has `energyDiff = s ^ 2`. -/
theorem energyDiff_saddleFerro_diag (s : ℝ) :
    energyDiff saddleFerroPotential (s • (kroneckerDelta (0 : ℤ) + kroneckerDelta 1))
      (shiftFoliation 0) (({0, 1} : Finset ℤ) : Set ℤ) = s ^ 2 := by
  rw [energyDiff_saddleFerro_twoSites (support_smul_diag_zero_one_subset s)]
  simp [kroneckerDelta_int]
  ring

/-- Discrepancy 1B (Proposition 8, `paper5.tex:604–627`): despite satisfying single-site
coercivity, on `{0, 1}` the set of `energyDiff` values for `saddleFerroPotential` at `β = 0` is
not bounded below. -/
theorem not_bddBelow_energyDiff_saddleFerro :
    ¬ BddBelow {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      energyDiff saddleFerroPotential φ (shiftFoliation 0)
        (({0, 1} : Finset ℤ) : Set ℤ) = r} := by
  rintro ⟨M, hM⟩
  let t : ℝ := max (1 - M) 1
  have hmem :
      -t ^ 2 ∈ {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
        energyDiff saddleFerroPotential φ (shiftFoliation 0)
          (({0, 1} : Finset ℤ) : Set ℤ) = r} :=
    ⟨t • kroneckerDelta 0,
      support_smul_kroneckerDelta_subset t 0 _
        (Finset.mem_coe.mpr (Finset.mem_insert_self 0 {1})),
      energyDiff_saddleFerro_axis t⟩
  have hle : M ≤ -t ^ 2 := hM hmem
  have ht1 : 1 ≤ t := le_max_right _ _
  have htM : 1 - M ≤ t := le_max_left _ _
  nlinarith

/-- Discrepancy 1B (Proposition 8, `paper5.tex:604–627`): on `{0, 1}` the set of `energyDiff`
values for `saddleFerroPotential` at `β = 0` is also not bounded above. -/
theorem not_bddAbove_energyDiff_saddleFerro :
    ¬ BddAbove {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      energyDiff saddleFerroPotential φ (shiftFoliation 0)
        (({0, 1} : Finset ℤ) : Set ℤ) = r} := by
  rintro ⟨M, hM⟩
  let s : ℝ := max (M + 1) 1
  have hmem :
      s ^ 2 ∈ {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
        energyDiff saddleFerroPotential φ (shiftFoliation 0)
          (({0, 1} : Finset ℤ) : Set ℤ) = r} :=
    ⟨s • (kroneckerDelta 0 + kroneckerDelta 1),
      support_smul_diag_zero_one_subset s, energyDiff_saddleFerro_diag s⟩
  have hle : s ^ 2 ≤ M := hM hmem
  have hs1 : 1 ≤ s := le_max_right _ _
  have hsM : M + 1 ≤ s := le_max_left _ _
  nlinarith

/-- Discrepancy 1B (Proposition 8, `paper5.tex:604–627`): under single-site coercivity alone,
neither a minimizer nor a maximizer of `energyDiff` over perturbations supported in `{0, 1}`
exists for `saddleFerroPotential` at `β = 0`. -/
theorem not_exists_extremizer_energyDiff_saddleFerro :
    (¬ ∃ φStar : ℤ → ℝ, Function.support φStar ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      ∀ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) →
        energyDiff saddleFerroPotential φStar (shiftFoliation 0)
          (({0, 1} : Finset ℤ) : Set ℤ) ≤
          energyDiff saddleFerroPotential φ (shiftFoliation 0) (({0, 1} : Finset ℤ) : Set ℤ)) ∧
    (¬ ∃ φStar : ℤ → ℝ, Function.support φStar ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      ∀ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) →
        energyDiff saddleFerroPotential φ (shiftFoliation 0) (({0, 1} : Finset ℤ) : Set ℤ) ≤
          energyDiff saddleFerroPotential φStar (shiftFoliation 0)
            (({0, 1} : Finset ℤ) : Set ℤ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φStar, _, hmin⟩
    apply not_bddBelow_energyDiff_saddleFerro
    refine ⟨energyDiff saddleFerroPotential φStar (shiftFoliation 0)
      (({0, 1} : Finset ℤ) : Set ℤ), ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    exact hmin φ hφ
  · rintro ⟨φStar, _, hmax⟩
    apply not_bddAbove_energyDiff_saddleFerro
    refine ⟨energyDiff saddleFerroPotential φStar (shiftFoliation 0)
      (({0, 1} : Finset ℤ) : Set ℤ), ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    exact hmax φ hφ

end SaddleFerroModel

section SaddleFoliationModel

/-- Difference-based quadratic interaction `Q(w)` on `Finset.Icc (-1) 2 = {-1, 0, 1, 2}`
creating a saddle on `{0, 1}` while vanishing along constant-leaf shifts `w + β`. -/
noncomputable def saddleFoliationQuad (w : (Finset.Icc (-1 : ℤ) 2) → ℝ) : ℝ :=
  2 * (w ⟨-1, by decide⟩ - w ⟨2, by decide⟩) ^ 2 +
    (3 / 2 : ℝ) * (w ⟨0, by decide⟩ - w ⟨1, by decide⟩) ^ 2 -
    (1 / 2 : ℝ) * (w ⟨-1, by decide⟩ - w ⟨0, by decide⟩) ^ 2 -
    (1 / 2 : ℝ) * (w ⟨-1, by decide⟩ - w ⟨1, by decide⟩) ^ 2 -
    (1 / 2 : ℝ) * (w ⟨0, by decide⟩ - w ⟨2, by decide⟩) ^ 2 -
    (1 / 2 : ℝ) * (w ⟨1, by decide⟩ - w ⟨2, by decide⟩) ^ 2

theorem saddleFoliationQuad_def (w : (Finset.Icc (-1 : ℤ) 2) → ℝ) :
    saddleFoliationQuad w =
      2 * (w ⟨-1, by decide⟩ - w ⟨2, by decide⟩) ^ 2 +
        (3 / 2 : ℝ) * (w ⟨0, by decide⟩ - w ⟨1, by decide⟩) ^ 2 -
        (1 / 2 : ℝ) * (w ⟨-1, by decide⟩ - w ⟨0, by decide⟩) ^ 2 -
        (1 / 2 : ℝ) * (w ⟨-1, by decide⟩ - w ⟨1, by decide⟩) ^ 2 -
        (1 / 2 : ℝ) * (w ⟨0, by decide⟩ - w ⟨2, by decide⟩) ^ 2 -
        (1 / 2 : ℝ) * (w ⟨1, by decide⟩ - w ⟨2, by decide⟩) ^ 2 := by
  rfl

/-- Translation-invariant lattice interaction potential on `ℤ` perturbing `harmonicFKPotential` by
`saddleFoliationQuad` on `Finset.Icc (-1) 2`: it satisfies `(A1)–(A4)`, `(A2)'`,
`IsFerromagneticTransitive`, `IsCoerciveInteraction`, and `IsSummableInteraction` with respect to
`shiftFoliation`, yet exhibits a two-site saddle on `{0, 1}` for every leaf `β : ℝ`. -/
noncomputable def saddleFoliationPotential : InteractionPotential ℤ :=
  fun B w ↦
    harmonicFKPotential B w +
      if h : B = Finset.Icc (-1 : ℤ) 2 then
        saddleFoliationQuad fun x ↦ w ⟨x.1, (Finset.ext_iff.mp h x.1).mpr x.2⟩
      else 0

theorem saddleFoliationPotential_def (B : Finset ℤ) (w : B → ℝ) :
    saddleFoliationPotential B w =
      harmonicFKPotential B w +
        if h : B = Finset.Icc (-1 : ℤ) 2 then
          saddleFoliationQuad fun x ↦ w ⟨x.1, (Finset.ext_iff.mp h x.1).mpr x.2⟩
        else 0 := by
  rfl

private theorem Icc_neg_one_two_ne_pair (k : ℤ) :
    Finset.Icc (-1 : ℤ) 2 ≠ ({k, k + 1} : Finset ℤ) := by
  intro h
  have hc := congrArg Finset.card h
  have h4 : (Finset.Icc (-1 : ℤ) 2).card = 4 := by decide
  rw [h4, Finset.card_pair (by omega)] at hc
  omega

private theorem diam_Icc_neg_one_two_le_three :
    Metric.diam ((Finset.Icc (-1 : ℤ) 2 : Finset ℤ) : Set ℤ) ≤ 3 := by
  refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
  rw [Int.dist_eq, abs_le]
  have h1 : (-3 : ℤ) ≤ x - y := by omega
  have h2 : x - y ≤ 3 := by omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Evaluation of `saddleFoliationPotential` on `Finset.Icc (-1) 2`. -/
theorem saddleFoliationPotential_box (w : (Finset.Icc (-1 : ℤ) 2) → ℝ) :
    saddleFoliationPotential (Finset.Icc (-1 : ℤ) 2) w = saddleFoliationQuad w := by
  rw [saddleFoliationPotential_def,
    harmonicFKPotential_eq_zero_of_not_pair fun k ↦ Icc_neg_one_two_ne_pair k,
    Pi.zero_apply, zero_add, dite_eq_left rfl]

/-- Outside `Finset.Icc (-1) 2`, `saddleFoliationPotential` coincides with
`harmonicFKPotential`. -/
theorem saddleFoliationPotential_eq_harmonicFK {B : Finset ℤ}
    (hB : B ≠ Finset.Icc (-1 : ℤ) 2) :
    saddleFoliationPotential B = harmonicFKPotential B := by
  ext w
  rw [saddleFoliationPotential_def, dite_eq_right hB, add_zero]

/-- On every nearest-neighbor pair `{k, k + 1}`, `saddleFoliationPotential` coincides with
`harmonicFKPotential`. -/
theorem saddleFoliationPotential_pair (k : ℤ) :
    saddleFoliationPotential {k, k + 1} = harmonicFKPotential {k, k + 1} :=
  saddleFoliationPotential_eq_harmonicFK (Icc_neg_one_two_ne_pair k).symm

/-- Clusters other than nearest-neighbor pairs `{k, k + 1}` and `Finset.Icc (-1) 2` have zero
interaction energy under `saddleFoliationPotential`. -/
theorem saddleFoliationPotential_eq_zero_of_ne {B : Finset ℤ}
    (hB : B ≠ Finset.Icc (-1 : ℤ) 2) (hpair : ∀ k : ℤ, B ≠ {k, k + 1}) :
    saddleFoliationPotential B = 0 := by
  rw [saddleFoliationPotential_eq_harmonicFK hB, harmonicFKPotential_eq_zero_of_not_pair hpair]

private theorem deriv_const_mul_sq_zero (c : ℝ) :
    deriv (fun t : ℝ ↦ c * t ^ 2) 0 = 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (c * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c
  rw [hd.deriv]
  norm_num

private theorem sitePartialDeriv_saddleFoliation_shift (β : ℝ) (B : Finset ℤ) (i : ℤ) :
    sitePartialDeriv saddleFoliationPotential B i (shiftFoliation β) = 0 := by
  by_cases hB : B = Finset.Icc (-1 : ℤ) 2
  · subst hB
    rw [sitePartialDeriv_def]
    have hfn :
        (fun t : ℝ ↦ saddleFoliationPotential (Finset.Icc (-1 : ℤ) 2)
          ((Finset.Icc (-1 : ℤ) 2).restrict (shiftFoliation β + t • kroneckerDelta i))) =
        fun t : ℝ ↦
          (2 * (kroneckerDelta i (-1) - kroneckerDelta i 2) ^ 2 +
            (3 / 2 : ℝ) * (kroneckerDelta i 0 - kroneckerDelta i 1) ^ 2 -
            (1 / 2 : ℝ) * (kroneckerDelta i (-1) - kroneckerDelta i 0) ^ 2 -
            (1 / 2 : ℝ) * (kroneckerDelta i (-1) - kroneckerDelta i 1) ^ 2 -
            (1 / 2 : ℝ) * (kroneckerDelta i 0 - kroneckerDelta i 2) ^ 2 -
            (1 / 2 : ℝ) * (kroneckerDelta i 1 - kroneckerDelta i 2) ^ 2) * t ^ 2 := by
      ext t
      rw [saddleFoliationPotential_box, saddleFoliationQuad_def]
      simp only [Finset.restrict, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftFoliation_apply]
      ring
    rw [hfn, deriv_const_mul_sq_zero]
  · have hsp : sitePartialDeriv saddleFoliationPotential B i (shiftFoliation β) =
        sitePartialDeriv harmonicFKPotential B i (shiftFoliation β) := by
      rw [sitePartialDeriv_def, sitePartialDeriv_def, saddleFoliationPotential_eq_harmonicFK hB]
    rw [hsp]
    by_cases hpair : ∃ k : ℤ, B = {k, k + 1}
    · obtain ⟨k, rfl⟩ := hpair
      by_cases hik : i = k
      · subst hik; rw [sitePartialDeriv_harmonicFK_pair_left]; simp
      · by_cases hi1 : i = k + 1
        · subst hi1; rw [sitePartialDeriv_harmonicFK_pair_right]; simp
        · exact sitePartialDeriv_eq_zero_of_notMem _ (by simp [hik, hi1]) _
    · push Not at hpair
      exact sitePartialDeriv_eq_zero_of_cluster_zero
        (harmonicFKPotential_eq_zero_of_not_pair hpair) i _

/-- `shiftFoliation` is a strict foliation of equilibria (`(A1)–(A4)` and `(A2)'`) for
`saddleFoliationPotential` at every `β : ℝ`. -/
theorem isStrictFoliation_saddleFoliationPotential :
    IsStrictFoliation saddleFoliationPotential shiftFoliation where
  equilibrium β := isEquilibrium_iff.mpr fun i ↦ by
    rw [summableEulerLagrange_iff, eulerLagrangeOp_def]
    simp_rw [sitePartialDeriv_saddleFoliation_shift]
    exact ⟨summable_zero, tsum_zero⟩
  mono _ := fun _ _ h ↦ by simpa using h
  tendsto_atTop _ := by simp only [shiftFoliation_apply]; exact tendsto_id
  tendsto_atBot _ := by simp only [shiftFoliation_apply]; exact tendsto_id
  surjective _ := fun y ↦ ⟨y, by simp⟩
  strictMono _ := fun _ _ h ↦ by simpa using h

/-- `saddleFoliationPotential` is ferromagnetically transitive with respect to
`shiftFoliation`. -/
theorem isFerromagneticTransitive_saddleFoliationPotential :
    IsFerromagneticTransitive saddleFoliationPotential shiftFoliation := by
  refine isFerromagneticTransitive_of_adj_int saddleFoliationPotential shiftFoliation
    (fun k ↦ {k, k + 1}) (fun k ↦ Finset.mem_insert_self _ _)
    (fun k ↦ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (fun k w ↦ ?_) (fun k w ↦ ?_)
  · have hsp : siteSecondPartialDeriv saddleFoliationPotential {k, k + 1} k (k + 1) w =
        siteSecondPartialDeriv harmonicFKPotential {k, k + 1} k (k + 1) w := by
      rw [siteSecondPartialDeriv_def, siteSecondPartialDeriv_def]
      congr 1; ext s
      rw [sitePartialDeriv_def, sitePartialDeriv_def, saddleFoliationPotential_pair]
    rw [hsp, siteSecondPartialDeriv_harmonicFK_pair]
    simp [kroneckerDelta_int, show k ≠ k + 1 by omega]
  · have hsp : siteSecondPartialDeriv saddleFoliationPotential {k, k + 1} (k + 1) k w =
        siteSecondPartialDeriv harmonicFKPotential {k, k + 1} (k + 1) k w := by
      rw [siteSecondPartialDeriv_def, siteSecondPartialDeriv_def]
      congr 1; ext s
      rw [sitePartialDeriv_def, sitePartialDeriv_def, saddleFoliationPotential_pair]
    rw [hsp, siteSecondPartialDeriv_harmonicFK_pair]
    simp [kroneckerDelta_int, show k + 1 ≠ k by omega]

private theorem saddleFoliation_restrict_split (B : Finset ℤ) (v : ℤ → ℝ) :
    saddleFoliationPotential B (B.restrict v) =
      harmonicFKPotential B (B.restrict v) +
        if B = Finset.Icc (-1 : ℤ) 2 then saddleFoliationQuad fun x ↦ v x.1 else 0 := by
  by_cases hB : B = Finset.Icc (-1 : ℤ) 2
  · rw [saddleFoliationPotential_def, dite_eq_left hB,
      ite_eq_left_iff.mpr fun h ↦ absurd hB h]
    rfl
  · rw [saddleFoliationPotential_eq_harmonicFK hB,
      ite_eq_right_iff.mpr fun h ↦ absurd h hB, add_zero]

private theorem saddleFoliation_quad_diff_eq (u : ℤ → ℝ) (i : ℤ) (t : ℝ) :
    saddleFoliationQuad (fun x ↦ (u + t • kroneckerDelta i) x.1) -
        saddleFoliationQuad (fun x ↦ u x.1) =
      if i = -1 then 1 * t ^ 2 + (2 * u (-1) + u 0 + u 1 - 4 * u 2) * t
      else if i = 0 then (1 / 2 : ℝ) * t ^ 2 + (u (-1) + u 0 - 3 * u 1 + u 2) * t
      else if i = 1 then (1 / 2 : ℝ) * t ^ 2 + (u (-1) - 3 * u 0 + u 1 + u 2) * t
      else if i = 2 then 1 * t ^ 2 + (-4 * u (-1) + u 0 + u 1 + 2 * u 2) * t
      else 0 := by
  rw [saddleFoliationQuad_def, saddleFoliationQuad_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hm1 : i = -1
  · subst hm1
    simp [kroneckerDelta_int]; ring
  · by_cases h0 : i = 0
    · subst h0
      simp [kroneckerDelta_int]; ring
    · by_cases h1 : i = 1
      · subst h1
        simp [kroneckerDelta_int]; ring
      · by_cases h2 : i = 2
        · subst h2
          simp [kroneckerDelta_int]; ring
        · simp [hm1, h0, h1, h2, kroneckerDelta_int, show (-1 : ℤ) ≠ i by omega,
            show (0 : ℤ) ≠ i by omega, show (1 : ℤ) ≠ i by omega, show (2 : ℤ) ≠ i by omega]

private theorem saddleFoliation_singleSite_quad (u : ℤ → ℝ) {S : Set ℤ} {i : ℤ} (hi : i ∈ S) :
    ∃ (a : ℝ) (_ : 0 < a) (b : ℝ), ∀ t : ℝ,
      (Summable fun B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} ↦
        saddleFoliationPotential B.1 (B.1.restrict (u + t • kroneckerDelta i)) -
          saddleFoliationPotential B.1 (B.1.restrict u)) ∧
      (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty},
        (saddleFoliationPotential B.1 (B.1.restrict (u + t • kroneckerDelta i)) -
          saddleFoliationPotential B.1 (B.1.restrict u))) =
        a * t ^ 2 + b * t + 0 := by
  let a₂ : ℝ :=
    if i = -1 then 1 else if i = 0 then (1 / 2 : ℝ) else if i = 1 then (1 / 2 : ℝ)
    else if i = 2 then 1 else 0
  let b₂ : ℝ :=
    if i = -1 then 2 * u (-1) + u 0 + u 1 - 4 * u 2
    else if i = 0 then u (-1) + u 0 - 3 * u 1 + u 2
    else if i = 1 then u (-1) - 3 * u 0 + u 1 + u 2
    else if i = 2 then -4 * u (-1) + u 0 + u 1 + 2 * u 2
    else 0
  have ha₂_nonneg : 0 ≤ a₂ := by
    dsimp [a₂]; split_ifs <;> norm_num
  have ha_pos : 0 < 1 + a₂ := by linarith
  let b₁ : ℝ := 2 * u i - u (i - 1) - u (i + 1)
  refine ⟨1 + a₂, ha_pos, b₁ + b₂, fun t ↦ ?_⟩
  let q : ℝ :=
    saddleFoliationQuad (fun x ↦ (u + t • kroneckerDelta i) x.1) -
      saddleFoliationQuad (fun x ↦ u x.1)
  have hq_eq : q = a₂ * t ^ 2 + b₂ * t := by
    dsimp only [q]
    rw [saddleFoliation_quad_diff_eq]
    dsimp [a₂, b₂]
    split_ifs <;> ring
  have hTerm : ∀ B : Finset ℤ,
      saddleFoliationPotential B (B.restrict (u + t • kroneckerDelta i)) -
          saddleFoliationPotential B (B.restrict u) =
        (harmonicFKPotential B (B.restrict (u + t • kroneckerDelta i)) -
          harmonicFKPotential B (B.restrict u)) +
        (if B = Finset.Icc (-1 : ℤ) 2 then q else 0) := by
    intro B
    rw [saddleFoliation_restrict_split, saddleFoliation_restrict_split]
    dsimp only [q]
    split_ifs <;> ring
  have hSumH := (harmonicFK_singleSite_sum u hi t).1
  have hTsumH := (harmonicFK_singleSite_sum u hi t).2
  by_cases hiB : i ∈ Finset.Icc (-1 : ℤ) 2
  · let B₀_sub : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} :=
      ⟨Finset.Icc (-1 : ℤ) 2, ⟨i, hiB, hi⟩⟩
    have hEqSub : ∀ B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty},
        (if B.1 = Finset.Icc (-1 : ℤ) 2 then q else 0) = if B = B₀_sub then q else 0 := by
      intro ⟨B, hB⟩
      by_cases h : B = Finset.Icc (-1 : ℤ) 2
      · have h' : (⟨B, hB⟩ : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty}) = B₀_sub :=
          Subtype.ext h
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0,
          ite_eq_left_iff.mpr fun h0 ↦ absurd h' h0]
      · have h' : (⟨B, hB⟩ : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty}) ≠ B₀_sub :=
          fun he ↦ h (congrArg Subtype.val he)
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h']
    have hSumQ : Summable fun B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} ↦
        if B.1 = Finset.Icc (-1 : ℤ) 2 then q else 0 := by
      simp_rw [hEqSub]
      exact (summable_of_ne_finset_zero (s := {B₀_sub}) fun B hB ↦ by
        rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hB (Finset.mem_singleton.mpr h0))])
    have hTsumQ : (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty},
        (if B.1 = Finset.Icc (-1 : ℤ) 2 then q else 0)) = q := by
      simp_rw [hEqSub]
      exact tsum_ite_eq B₀_sub (fun _ ↦ q)
    have hSumTot := hSumH.add hSumQ
    have hTsumTot := hSumH.tsum_add hSumQ
    refine ⟨by simpa only [hTerm] using hSumTot, ?_⟩
    simp_rw [hTerm]
    rw [hTsumTot, hTsumH, hTsumQ, hq_eq]
    dsimp [b₁]
    ring
  · have hq0 : q = 0 := by
      rw [hq_eq]
      simp only [Finset.mem_Icc, not_and, not_le] at hiB
      have hne1 : i ≠ -1 := by omega
      have hne0 : i ≠ 0 := by omega
      have hne1' : i ≠ 1 := by omega
      have hne2 : i ≠ 2 := by omega
      dsimp [a₂, b₂]
      simp [hne1, hne0, hne1', hne2]
    have hSumQ : Summable fun B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} ↦
        if B.1 = Finset.Icc (-1 : ℤ) 2 then q else 0 := by
      simp [hq0, summable_zero]
    have hTsumQ : (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty},
        (if B.1 = Finset.Icc (-1 : ℤ) 2 then q else 0)) = 0 := by
      simp [hq0]
    have hSumTot := hSumH.add hSumQ
    have hTsumTot := hSumH.tsum_add hSumQ
    refine ⟨by simpa only [hTerm] using hSumTot, ?_⟩
    simp_rw [hTerm]
    rw [hTsumTot, hTsumH, hTsumQ]
    simp only [Finset.mem_Icc, not_and, not_le] at hiB
    have hne1 : i ≠ -1 := by omega
    have hne0 : i ≠ 0 := by omega
    have hne1' : i ≠ 1 := by omega
    have hne2 : i ≠ 2 := by omega
    dsimp [a₂, b₁, b₂]
    simp [hne1, hne0, hne1', hne2]

/-- `saddleFoliationPotential` satisfies single-site coercivity (Eq. (12)) with
respect to `shiftFoliation`. -/
theorem isCoerciveInteraction_saddleFoliationPotential :
    IsCoerciveInteraction saddleFoliationPotential shiftFoliation := by
  rw [isCoerciveInteraction_iff]
  intro β φ _ i hi
  obtain ⟨a, ha, b, hab⟩ := saddleFoliation_singleSite_quad (shiftFoliation β + φ) hi
  refine ⟨fun t ↦ (hab t).1, ?_⟩
  have heq : (fun t : ℝ ↦
      ∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty},
        (saddleFoliationPotential B.1
            (B.1.restrict (shiftFoliation β + φ + t • kroneckerDelta i)) -
          saddleFoliationPotential B.1 (B.1.restrict (shiftFoliation β + φ)))) =
      fun t : ℝ ↦ a * t ^ 2 + b * t + 0 := by
    ext t
    exact (hab t).2
  rw [heq]
  exact tendsto_quad_cocompact ha _ _

/-- `saddleFoliationPotential` has finite range `4`. -/
theorem isFiniteRangeInteraction_saddleFoliationPotential :
    IsFiniteRangeInteraction saddleFoliationPotential 4 := by
  rw [isFiniteRangeInteraction_iff]
  intro B hdiam
  refine saddleFoliationPotential_eq_zero_of_ne ?_ ?_
  · intro hB
    subst hB
    linarith [diam_Icc_neg_one_two_le_three]
  · intro k hB
    subst hB
    linarith [diam_pair_int_le_one k]

/-- `saddleFoliationPotential` satisfies `IsSummableInteraction` with respect to
`shiftFoliation`. -/
theorem isSummableInteraction_saddleFoliationPotential :
    IsSummableInteraction saddleFoliationPotential shiftFoliation :=
  isSummableInteraction_of_finiteRange hasFiniteMetricBalls_int shiftFoliation
    isFiniteRangeInteraction_saddleFoliationPotential

private theorem saddleFoliation_shift_zero (β : ℝ) (B : Finset ℤ) :
    saddleFoliationPotential B (B.restrict (shiftFoliation β)) = 0 := by
  by_cases hB : B = Finset.Icc (-1 : ℤ) 2
  · subst hB
    rw [saddleFoliationPotential_box, saddleFoliationQuad_def]
    simp [Finset.restrict]
  · rw [saddleFoliationPotential_eq_harmonicFK hB, harmonicFK_shiftFoliation_zero]

private theorem harmonicFK_restrict_pair_eval (k a b : ℤ) (ha : a = k) (hb : b = k + 1)
    (u : ℤ → ℝ) :
    harmonicFKPotential ({a, b} : Finset ℤ) (({a, b} : Finset ℤ).restrict u) =
      (1 / 2 : ℝ) * (u a - u b) ^ 2 := by
  subst ha; subst hb
  rw [harmonicFKPotential_pair]
  simp [Finset.restrict]

private theorem energyDiff_saddleFoliation_twoSites (β : ℝ) {φ : ℤ → ℝ}
    (hsupp : Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ)) :
    energyDiff saddleFoliationPotential φ (shiftFoliation β) (({0, 1} : Finset ℤ) : Set ℤ) =
      -((3 / 2 : ℝ) * φ 0 ^ 2 - 4 * φ 0 * φ 1 + (3 / 2 : ℝ) * φ 1 ^ 2) := by
  let F : Finset (Finset ℤ) :=
    {({-1, 0} : Finset ℤ), {0, 1}, {1, 2}, Finset.Icc (-1 : ℤ) 2}
  let f : Finset ℤ → ℝ := fun B ↦
    saddleFoliationPotential B (B.restrict (shiftFoliation β)) -
      saddleFoliationPotential B (B.restrict (shiftFoliation β + φ))
  have hφ_zero : ∀ q : ℤ, q ≠ 0 → q ≠ 1 → φ q = 0 := by
    intro q h0 h1
    by_contra hne
    have hmem := hsupp hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl <;> contradiction
  have hSupp : ∀ B : Finset ℤ, f B ≠ 0 →
      ((B : Set ℤ) ∩ (({0, 1} : Finset ℤ) : Set ℤ)).Nonempty ∧ B ∈ F := by
    intro B hne
    have hinter : ((B : Set ℤ) ∩ (({0, 1} : Finset ℤ) : Set ℤ)).Nonempty := by
      by_contra hdisj
      apply hne
      have hdisj' : ¬ ((B : Set ℤ) ∩ Function.support φ).Nonempty := fun ⟨q, hqB, hqφ⟩ ↦
        hdisj ⟨q, hqB, hsupp hqφ⟩
      exact cluster_energy_diff_eq_zero_of_disjoint_support saddleFoliationPotential
        (shiftFoliation β) (B := B) (φ := φ) hdisj'
    refine ⟨hinter, ?_⟩
    by_cases hB₀ : B = Finset.Icc (-1 : ℤ) 2
    · subst hB₀
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · have hpair : ∃ k : ℤ, B = {k, k + 1} := by
        by_contra hnot; push Not at hnot
        exact hne (by simp [f, saddleFoliationPotential_eq_zero_of_ne hB₀ hnot])
      obtain ⟨k, rfl⟩ := hpair
      obtain ⟨q, hqB, hqS⟩ := hinter
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hqB hqS
      have hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl | rfl
      · rw [show ({-1, (-1 : ℤ) + 1} : Finset ℤ) = {-1, 0} by norm_num]
        exact Finset.mem_insert_self _ _
      · rw [show ({0, (0 : ℤ) + 1} : Finset ℤ) = {0, 1} by norm_num]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [show ({1, (1 : ℤ) + 1} : Finset ℤ) = {1, 2} by norm_num]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [energyDiff_def]
  change (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ (({0, 1} : Finset ℤ) : Set ℤ)).Nonempty},
    f B.1) = _
  rw [tsum_inter_eq_sum (f := f) F hSupp]
  have hn1 : ({-1, 0} : Finset ℤ) ∉
      ({({0, 1} : Finset ℤ), {1, 2}, Finset.Icc (-1 : ℤ) 2} : Finset (Finset ℤ)) := by
    decide
  have hn2 : ({0, 1} : Finset ℤ) ∉
      ({({1, 2} : Finset ℤ), Finset.Icc (-1 : ℤ) 2} : Finset (Finset ℤ)) := by
    decide
  have hn3 : ({1, 2} : Finset ℤ) ≠ Finset.Icc (-1 : ℤ) 2 := by decide
  dsimp only [F]
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_pair hn3]
  dsimp only [f]
  rw [saddleFoliation_shift_zero, saddleFoliation_shift_zero, saddleFoliation_shift_zero,
    saddleFoliation_shift_zero]
  rw [saddleFoliationPotential_eq_harmonicFK (by decide),
    saddleFoliationPotential_eq_harmonicFK (by decide),
    saddleFoliationPotential_eq_harmonicFK (by decide),
    saddleFoliationPotential_box]
  rw [harmonicFK_restrict_pair_eval (-1) (-1) 0 rfl (by norm_num),
    harmonicFK_restrict_pair_eval 0 0 1 rfl (by norm_num),
    harmonicFK_restrict_pair_eval 1 1 2 rfl (by norm_num),
    saddleFoliationQuad_def]
  simp only [Finset.restrict, Pi.add_apply, shiftFoliation_apply, zero_sub]
  rw [hφ_zero (-1) (by omega) (by omega), hφ_zero 2 (by omega) (by omega)]
  ring

/-- For every leaf `β : ℝ`, along coordinate-axis perturbations `t • δ₀`,
`saddleFoliationPotential` on `S = {0, 1}` has `energyDiff = -(3 / 2 : ℝ) * t ^ 2`. -/
theorem energyDiff_saddleFoliation_axis (β t : ℝ) :
    energyDiff saddleFoliationPotential (t • kroneckerDelta (0 : ℤ)) (shiftFoliation β)
      (({0, 1} : Finset ℤ) : Set ℤ) = -(3 / 2 : ℝ) * t ^ 2 := by
  rw [energyDiff_saddleFoliation_twoSites β (support_smul_kroneckerDelta_subset t 0 _
    (Finset.mem_coe.mpr (Finset.mem_insert_self 0 {1})))]
  simp [kroneckerDelta_int]

/-- For every leaf `β : ℝ`, along diagonal perturbations `s • (δ₀ + δ₁)`,
`saddleFoliationPotential` on `S = {0, 1}` has `energyDiff = s ^ 2`. -/
theorem energyDiff_saddleFoliation_diag (β s : ℝ) :
    energyDiff saddleFoliationPotential (s • (kroneckerDelta (0 : ℤ) + kroneckerDelta 1))
      (shiftFoliation β) (({0, 1} : Finset ℤ) : Set ℤ) = s ^ 2 := by
  rw [energyDiff_saddleFoliation_twoSites β (support_smul_diag_zero_one_subset s)]
  simp [kroneckerDelta_int]
  ring

/-- Discrepancy 1B (Proposition 8, `paper5.tex:604–627`) for every leaf `β : ℝ`: despite
satisfying `(A1)–(A4)`, `(A2)'`, `IsFerromagneticTransitive`, `IsCoerciveInteraction`, and
`IsSummableInteraction`, on `{0, 1}` the set of `energyDiff` values for
`saddleFoliationPotential` at `shiftFoliation β` is not bounded below. -/
theorem not_bddBelow_energyDiff_saddleFoliation (β : ℝ) :
    ¬ BddBelow {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      energyDiff saddleFoliationPotential φ (shiftFoliation β)
        (({0, 1} : Finset ℤ) : Set ℤ) = r} := by
  rintro ⟨M, hM⟩
  let t : ℝ := max (1 - M) 1
  have hmem :
      -(3 / 2 : ℝ) * t ^ 2 ∈
        {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
          energyDiff saddleFoliationPotential φ (shiftFoliation β)
            (({0, 1} : Finset ℤ) : Set ℤ) = r} :=
    ⟨t • kroneckerDelta 0,
      support_smul_kroneckerDelta_subset t 0 _
        (Finset.mem_coe.mpr (Finset.mem_insert_self 0 {1})),
      energyDiff_saddleFoliation_axis β t⟩
  have hle : M ≤ -(3 / 2 : ℝ) * t ^ 2 := hM hmem
  have ht1 : 1 ≤ t := le_max_right _ _
  have htM : 1 - M ≤ t := le_max_left _ _
  nlinarith

/-- Discrepancy 1B (Proposition 8, `paper5.tex:604–627`) for every leaf `β : ℝ`: on `{0, 1}`
the set of `energyDiff` values for `saddleFoliationPotential` at `shiftFoliation β` is also not
bounded above. -/
theorem not_bddAbove_energyDiff_saddleFoliation (β : ℝ) :
    ¬ BddAbove {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      energyDiff saddleFoliationPotential φ (shiftFoliation β)
        (({0, 1} : Finset ℤ) : Set ℤ) = r} := by
  rintro ⟨M, hM⟩
  let s : ℝ := max (M + 1) 1
  have hmem :
      s ^ 2 ∈ {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
        energyDiff saddleFoliationPotential φ (shiftFoliation β)
          (({0, 1} : Finset ℤ) : Set ℤ) = r} :=
    ⟨s • (kroneckerDelta 0 + kroneckerDelta 1),
      support_smul_diag_zero_one_subset s, energyDiff_saddleFoliation_diag β s⟩
  have hle : s ^ 2 ≤ M := hM hmem
  have hs1 : 1 ≤ s := le_max_right _ _
  have hsM : M + 1 ≤ s := le_max_left _ _
  nlinarith

/-- Discrepancy 1B (Proposition 8, `paper5.tex:604–627`) for every leaf `β : ℝ`: even under
`IsStrictFoliation`, `IsFerromagneticTransitive`, `IsCoerciveInteraction`, and
`IsSummableInteraction`, neither a minimizer nor a maximizer of `energyDiff` over perturbations
supported in `{0, 1}` exists for `saddleFoliationPotential` at `shiftFoliation β`. -/
theorem not_exists_extremizer_energyDiff_saddleFoliation (β : ℝ) :
    (¬ ∃ φStar : ℤ → ℝ, Function.support φStar ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      ∀ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) →
        energyDiff saddleFoliationPotential φStar (shiftFoliation β)
          (({0, 1} : Finset ℤ) : Set ℤ) ≤
          energyDiff saddleFoliationPotential φ (shiftFoliation β)
            (({0, 1} : Finset ℤ) : Set ℤ)) ∧
    (¬ ∃ φStar : ℤ → ℝ, Function.support φStar ⊆ (({0, 1} : Finset ℤ) : Set ℤ) ∧
      ∀ φ : ℤ → ℝ, Function.support φ ⊆ (({0, 1} : Finset ℤ) : Set ℤ) →
        energyDiff saddleFoliationPotential φ (shiftFoliation β) (({0, 1} : Finset ℤ) : Set ℤ) ≤
          energyDiff saddleFoliationPotential φStar (shiftFoliation β)
            (({0, 1} : Finset ℤ) : Set ℤ)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φStar, _, hmin⟩
    apply not_bddBelow_energyDiff_saddleFoliation β
    refine ⟨energyDiff saddleFoliationPotential φStar (shiftFoliation β)
      (({0, 1} : Finset ℤ) : Set ℤ), ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    exact hmin φ hφ
  · rintro ⟨φStar, _, hmax⟩
    apply not_bddAbove_energyDiff_saddleFoliation β
    refine ⟨energyDiff saddleFoliationPotential φStar (shiftFoliation β)
      (({0, 1} : Finset ℤ) : Set ℤ), ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    exact hmax φ hφ

end SaddleFoliationModel

end Papers.arxiv_1506_03582
