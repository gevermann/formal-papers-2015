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

public import Papers.arxiv_1506_03582.GraphContact
public import Papers.arxiv_1506_03582.LocalVariational
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Genuine-Carrier Counterexamples: Harmonic Model, Sign, and Omitted Contact

This module constructs the standard harmonic nearest-neighbor lattice interaction potential on
`Λ = ℤ` (`harmonicFKPotential`, `shiftFoliation`) and proves two statement discrepancies
documented in `README.md` (`## Formalization Notes`) under standard Lean axioms (see
`SaddleCounterexamples.lean` for the multi-site coercivity saddle counterexamples):

1. **Standard harmonic nearest-neighbor model** (`harmonicFKPotential`, `shiftFoliation`):
   satisfies `IsFerromagnetic`, `IsStrictFoliation` (hence `IsFoliation`),
   `IsFerromagneticTransitive`, `IsCoerciveInteraction`, `IsFiniteSetCoerciveInteraction`,
   `IsFiniteRangeInteraction` of range `2`, and `IsSummableInteraction`.
2. **Sign of the finite-volume variational problem** (Proposition 8, `paper5.tex:617–619`): for
   `harmonicFKPotential` and `shiftFoliation 0` on `S = {0}`,
   `energyDiff` along `t • δ₀` equals `-t ^ 2`, so the set of values is not bounded below and
   admits no minimizer, whereas `0` attains the supremum.
3. **Omitted contact hypothesis** (Proposition 11 and Proposition 12,
   `paper5.tex:742–752, 765–782`): for `harmonicFKPotential` with `uStar = shiftFoliation 0` and
   `η = shiftFoliation 1 - shiftFoliation 0 = 1`, all printed hypotheses of the single-site and
   connected-set contact propositions hold simultaneously at `iStar = 0` and `S = {0}`, yet
   `η 1 = 1` is nonzero at distance `1`.
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set SimpleGraph

section Helpers

theorem min'_pair_int (k : ℤ) (h : ({k, k + 1} : Finset ℤ).Nonempty) :
    ({k, k + 1} : Finset ℤ).min' h = k := by
  rw [Finset.min'_eq_iff]
  exact ⟨Finset.mem_insert_self k {k + 1}, fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega⟩

theorem pair_int_inj {k₁ k₂ : ℤ}
    (h : ({k₁, k₁ + 1} : Finset ℤ) = {k₂, k₂ + 1}) : k₁ = k₂ := by
  have h1 : ({k₁, k₁ + 1} : Finset ℤ).Nonempty := ⟨k₁, Finset.mem_insert_self _ _⟩
  have h2 : ({k₂, k₂ + 1} : Finset ℤ).Nonempty := ⟨k₂, Finset.mem_insert_self _ _⟩
  have hm : ({k₁, k₁ + 1} : Finset ℤ).min' h1 = ({k₂, k₂ + 1} : Finset ℤ).min' h2 := by congr 1
  rw [min'_pair_int k₁ h1, min'_pair_int k₂ h2] at hm
  exact hm

theorem finset_val_congr {B : Finset ℤ} (w : B → ℝ) {a b : ℤ} (hab : a = b)
    (ha : a ∈ B) (hb : b ∈ B) : w ⟨a, ha⟩ = w ⟨b, hb⟩ :=
  congrArg w (Subtype.ext hab)

theorem kroneckerDelta_int (i j : ℤ) :
    kroneckerDelta i j = if j = i then 1 else 0 := by
  rw [kroneckerDelta_apply, Set.indicator_apply]
  simp [Set.mem_singleton_iff]

theorem deriv_half_sq_add (c d : ℝ) :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (c + d * t) ^ 2) 0 = c * d := by
  have hd :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul d).const_add c).pow 2).const_mul (1 / 2 : ℝ)
  have heq : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (c + d * t) ^ 2) 0 =
      (1 / 2 : ℝ) * (↑(2 : ℕ) * (c + d * id 0) ^ (2 - 1) * (d * 1)) := hd.deriv
  rw [heq]; norm_num; ring

theorem deriv_sq_add (c : ℝ) : deriv (fun t : ℝ ↦ (c + t) ^ 2) 0 = 2 * c := by
  have hd := ((hasDerivAt_id (0 : ℝ)).const_add c).pow 2
  have heq : deriv (fun t : ℝ ↦ (c + t) ^ 2) 0 = ↑(2 : ℕ) * (c + id 0) ^ (2 - 1) * 1 := hd.deriv
  rw [heq]; norm_num

theorem deriv_affine (a b : ℝ) : deriv (fun t : ℝ ↦ a + b * t) 0 = b := by
  have hd := ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
  have heq : deriv (fun t : ℝ ↦ a + b * t) 0 = b * 1 := hd.deriv
  rw [heq, mul_one]

theorem diam_pair_int_le_one (k : ℤ) :
    Metric.diam (({k, k + 1} : Finset ℤ) : Set ℤ) ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rw [Int.dist_eq]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [abs_le]

theorem summable_inter_of_finset {S : Set ℤ} (F : Finset (Finset ℤ)) {f : Finset ℤ → ℝ}
    (hSupp : ∀ B : Finset ℤ, f B ≠ 0 → ((B : Set ℤ) ∩ S).Nonempty ∧ B ∈ F) :
    Summable fun B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} ↦ f B.1 :=
  (summable_of_ne_finset_zero (s := F) fun B hBF ↦
    by_contra fun h0 ↦ hBF (hSupp B h0).2).comp_injective Subtype.val_injective

theorem tsum_inter_eq_sum {S : Set ℤ} (F : Finset (Finset ℤ)) {f : Finset ℤ → ℝ}
    (hSupp : ∀ B : Finset ℤ, f B ≠ 0 → ((B : Set ℤ) ∩ S).Nonempty ∧ B ∈ F) :
    (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty}, f B.1) = ∑ B ∈ F, f B := by
  have hsub : Function.support f ⊆ {B : Finset ℤ | ((B : Set ℤ) ∩ S).Nonempty} :=
    fun B hB ↦ (hSupp B hB).1
  change (∑' B : ↑{B : Finset ℤ | ((B : Set ℤ) ∩ S).Nonempty}, f B.1) = ∑ B ∈ F, f B
  rw [tsum_subtype_eq_of_support_subset hsub]
  exact tsum_eq_sum fun B hBF ↦ by_contra fun h0 ↦ hBF (hSupp B h0).2

theorem tendsto_quad_cocompact {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (cocompact ℝ) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let T : ℝ := max (M - c) 0 + 1
  let R : ℝ := max 1 ((|b| + T) / a)
  refine Filter.mem_cocompact.mpr ⟨Set.Icc (-R) R, isCompact_Icc, fun t ht ↦ ?_⟩
  have hR_lt : R < |t| := by by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
  have ht1 : 1 < |t| := lt_of_le_of_lt (le_max_left _ _) hR_lt
  have hba : |b| + T < a * |t| := by
    have h1 := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) hR_lt); linarith
  have hT_pos : 0 < T := by dsimp [T]; linarith [le_max_right (M - c) 0]
  have hprod : T ≤ |t| * (a * |t| - |b|) := by nlinarith
  have hquad : T ≤ a * t ^ 2 - |b| * |t| := by
    linarith [hprod, show |t| * (a * |t| - |b|) = a * t ^ 2 - |b| * |t| by rw [← sq_abs t]; ring]
  have hbt : -(|b| * |t|) ≤ b * t := by
    have habs : -(b * t) ≤ |b * t| := neg_le_abs (b * t); rw [abs_mul] at habs; linarith
  have hM : M - c + 1 ≤ T := by dsimp [T]; linarith [le_max_left (M - c) 0]
  change M ≤ a * t ^ 2 + b * t + c; linarith

private theorem telescope_int (f : ℤ → ℝ) {m n : ℤ} (hmn : m ≤ n) :
    f n - f m = ∑ k ∈ Finset.Icc m (n - 1), (f (k + 1) - f k) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn)
  have hnd : n = m + (d : ℤ) := by omega
  subst hnd; clear hmn hd
  induction d with
  | zero =>
    have hIcc : Finset.Icc m (m + ((0 : ℕ) : ℤ) - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hIcc]; simp
  | succ d ih =>
    have hsplit : Finset.Icc m (m + ((d + 1 : ℕ) : ℤ) - 1) =
        insert (m + (d : ℤ)) (Finset.Icc m (m + (d : ℤ) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + (d : ℤ) ∉ Finset.Icc m (m + (d : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ← ih,
      show m + ((d + 1 : ℕ) : ℤ) = m + (d : ℤ) + 1 by omega]
    ring

theorem isFerromagneticTransitive_of_adj_int (H : InteractionPotential ℤ)
    (u : ℝ → ℤ → ℝ) (B : ℤ → Finset ℤ)
    (hMemL : ∀ k : ℤ, k ∈ B k) (hMemR : ∀ k : ℤ, k + 1 ∈ B k)
    (hNegL : ∀ (k : ℤ) (w : ℤ → ℝ), siteSecondPartialDeriv H (B k) k (k + 1) w < 0)
    (hNegR : ∀ (k : ℤ) (w : ℤ → ℝ), siteSecondPartialDeriv H (B k) (k + 1) k w < 0) :
    IsFerromagneticTransitive H u := by
  rw [isFerromagneticTransitive_iff]
  intro p q
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hk1 : 1 ≤ (q - p).toNat := by omega
    have hkq : ((q - p).toNat : ℤ) = q - p := by omega
    refine ⟨(q - p).toNat, hk1, fun m ↦ p + (m.1 : ℤ), fun m ↦ B (p + (m.1 : ℤ)), by simp,
      by simp [Fin.val_last, hkq], fun m ↦ ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact ⟨by omega, hMemL _, hMemR _, fun β φ _ ↦ hNegL _ (u β + φ)⟩
  · refine ⟨2, by decide, fun m ↦ if m.1 = 1 then p + 1 else p, fun _ ↦ B p, rfl, rfl, fun m ↦ ?_⟩
    fin_cases m
    · simp only [Fin.zero_eta, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
        zero_ne_one, ↓reduceIte]
      exact ⟨by omega, hMemL p, hMemR p, fun β φ _ ↦ hNegL p (u β + φ)⟩
    · simp only [Fin.mk_one, Fin.val_castSucc, Fin.val_succ, Fin.val_one, ↓reduceIte]
      change p + 1 ≠ p ∧ p + 1 ∈ B p ∧ p ∈ B p ∧ _
      exact ⟨by omega, hMemR p, hMemL p, fun β φ _ ↦ hNegR p (u β + φ)⟩
  · have hk1 : 1 ≤ (p - q).toNat := by omega
    have hkp : ((p - q).toNat : ℤ) = p - q := by omega
    refine ⟨(p - q).toNat, hk1, fun m ↦ p - (m.1 : ℤ), fun m ↦ B (p - (m.1 : ℤ) - 1),
      by simp, by simp [Fin.val_last, hkp], fun m ↦ ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    let k : ℤ := p - (m.1 : ℤ) - 1
    have hL : k + 1 = p - (m.1 : ℤ) := by dsimp [k]; omega
    have hR : k = p - ((m.1 : ℤ) + 1) := by dsimp [k]; omega
    refine ⟨by omega, ?_, ?_, fun β φ _ ↦ ?_⟩
    · exact @Eq.subst ℤ (fun x ↦ x ∈ B k) (k + 1) _ hL (hMemR k)
    · exact @Eq.subst ℤ (fun x ↦ x ∈ B k) k _ hR (hMemL k)
    · have h1 := @Eq.subst ℤ
        (fun y ↦ siteSecondPartialDeriv H (B k) (k + 1) y (u β + φ) < 0) k _ hR
        (hNegR k (u β + φ))
      exact @Eq.subst ℤ
        (fun x ↦ siteSecondPartialDeriv H (B k) x (p - ((m.1 : ℤ) + 1)) (u β + φ) < 0)
        (k + 1) _ hL h1

private theorem isGraphConnectedSet_singleton_int (G : SimpleGraph ℤ) (a : ℤ) :
    IsGraphConnectedSet G ({a} : Set ℤ) := by
  rw [isGraphConnectedSet_iff]
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨a, Set.mem_singleton a⟩⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy; exact ⟨SimpleGraph.Walk.nil⟩

theorem support_smul_kroneckerDelta_subset (t : ℝ) (i : ℤ) (S : Set ℤ) (hi : i ∈ S) :
    Function.support (t • kroneckerDelta i) ⊆ S := by
  intro k hk
  by_cases hki : k = i
  · exact hki ▸ hi
  · exact False.elim (hk (by simp [kroneckerDelta_int, hki]))

end Helpers

section HarmonicModel

/-- Standard harmonic nearest-neighbor lattice interaction potential on `ℤ`, assigning
`(1 / 2) * (w k - w (k + 1)) ^ 2` to each nearest-neighbor bond `{k, k + 1}` and `0` to all
other clusters. -/
noncomputable def harmonicFKPotential : InteractionPotential ℤ :=
  fun B w ↦
    if h : B.Nonempty then
      if heq : B = {B.min' h, B.min' h + 1} then
        (1 / 2 : ℝ) *
          (w ⟨B.min' h, Finset.min'_mem B h⟩ -
            w ⟨B.min' h + 1, (Finset.ext_iff.mp heq (B.min' h + 1)).mpr
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩) ^ 2
      else 0
    else 0

theorem harmonicFKPotential_def (B : Finset ℤ) (w : B → ℝ) :
    harmonicFKPotential B w =
      if h : B.Nonempty then
        if heq : B = {B.min' h, B.min' h + 1} then
          (1 / 2 : ℝ) *
            (w ⟨B.min' h, Finset.min'_mem B h⟩ -
              w ⟨B.min' h + 1, (Finset.ext_iff.mp heq (B.min' h + 1)).mpr
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩) ^ 2
        else 0
      else 0 := by rfl

/-- Evaluation of `harmonicFKPotential` on a nearest-neighbor pair `{k, k + 1}`. -/
theorem harmonicFKPotential_pair (k : ℤ) (w : ({k, k + 1} : Finset ℤ) → ℝ) :
    harmonicFKPotential {k, k + 1} w =
      (1 / 2 : ℝ) *
        (w ⟨k, Finset.mem_insert_self k {k + 1}⟩ -
          w ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self (k + 1))⟩) ^ 2 := by
  rw [harmonicFKPotential_def]
  split_ifs with hne heq
  · have hmin : ({k, k + 1} : Finset ℤ).min' hne = k := min'_pair_int k hne
    rw [finset_val_congr w hmin (Finset.min'_mem _ hne) (Finset.mem_insert_self k {k + 1}),
      finset_val_congr w (congrArg (· + 1) hmin) _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (k + 1)))]
  · exact False.elim (heq (by rw [min'_pair_int k hne]))
  · exact False.elim (hne ⟨k, Finset.mem_insert_self _ _⟩)

/-- Clusters other than nearest-neighbor pairs `{k, k + 1}` carry zero interaction energy under
`harmonicFKPotential`. -/
theorem harmonicFKPotential_eq_zero_of_not_pair {B : Finset ℤ}
    (hnot : ∀ k : ℤ, B ≠ {k, k + 1}) : harmonicFKPotential B = 0 := by
  ext w; rw [harmonicFKPotential_def]; split_ifs with _ heq
  · exact False.elim (hnot _ heq)
  · rfl
  · rfl

/-- Constant-leaf shift foliation `u^β_i = β` on `ℤ`. -/
def shiftFoliation : ℝ → ℤ → ℝ := fun β _ ↦ β

theorem shiftFoliation_def : shiftFoliation = fun β _ ↦ β := by rfl

@[simp]
theorem shiftFoliation_apply (β : ℝ) (i : ℤ) : shiftFoliation β i = β := by rfl

theorem sitePartialDeriv_harmonicFK_pair_left (k : ℤ) (u : ℤ → ℝ) :
    sitePartialDeriv harmonicFKPotential {k, k + 1} k u = u k - u (k + 1) := by
  rw [sitePartialDeriv_def]
  have hfn :
      (fun t : ℝ ↦ harmonicFKPotential {k, k + 1}
        (({k, k + 1} : Finset ℤ).restrict (u + t • kroneckerDelta k))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ((u k - u (k + 1)) + 1 * t) ^ 2 := by
    ext t; rw [harmonicFKPotential_pair]
    simp [Finset.restrict, kroneckerDelta_int, show k + 1 ≠ k by omega]; ring
  rw [hfn, deriv_half_sq_add, mul_one]

theorem sitePartialDeriv_harmonicFK_pair_right (k : ℤ) (u : ℤ → ℝ) :
    sitePartialDeriv harmonicFKPotential {k, k + 1} (k + 1) u = u (k + 1) - u k := by
  rw [sitePartialDeriv_def]
  have hfn :
      (fun t : ℝ ↦ harmonicFKPotential {k, k + 1}
        (({k, k + 1} : Finset ℤ).restrict (u + t • kroneckerDelta (k + 1)))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ((u k - u (k + 1)) + (-1) * t) ^ 2 := by
    ext t; rw [harmonicFKPotential_pair]
    simp [Finset.restrict, kroneckerDelta_int, show k ≠ k + 1 by omega]; ring
  rw [hfn, deriv_half_sq_add]; ring

theorem siteSecondPartialDeriv_harmonicFK_pair (k p q : ℤ) (u : ℤ → ℝ) :
    siteSecondPartialDeriv harmonicFKPotential {k, k + 1} p q u =
      if p = k then kroneckerDelta q k - kroneckerDelta q (k + 1)
      else if p = k + 1 then kroneckerDelta q (k + 1) - kroneckerDelta q k
      else 0 := by
  by_cases hpk : p = k
  · subst hpk; rw [siteSecondPartialDeriv_def]; simp only [↓reduceIte]
    have hfn : (fun s : ℝ ↦
        sitePartialDeriv harmonicFKPotential {p, p + 1} p (u + s • kroneckerDelta q)) =
        fun s : ℝ ↦ (u p - u (p + 1)) + (kroneckerDelta q p - kroneckerDelta q (p + 1)) * s := by
      ext s; rw [sitePartialDeriv_harmonicFK_pair_left]; simp; ring
    rw [hfn, deriv_affine]
  · by_cases hp1 : p = k + 1
    · subst hp1; rw [siteSecondPartialDeriv_def]; simp only [hpk, ↓reduceIte]
      have hfn : (fun s : ℝ ↦ sitePartialDeriv harmonicFKPotential {k, k + 1} (k + 1)
          (u + s • kroneckerDelta q)) =
          fun s : ℝ ↦
            (u (k + 1) - u k) + (kroneckerDelta q (k + 1) - kroneckerDelta q k) * s := by
        ext s; rw [sitePartialDeriv_harmonicFK_pair_right]; simp; ring
      rw [hfn, deriv_affine]
    · have hpnot : p ∉ ({k, k + 1} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [siteSecondPartialDeriv_eq_zero_of_notMem_left _ hpnot]
      simp only [hpk, hp1, ↓reduceIte]

/-- `harmonicFKPotential` is `C²` and ferromagnetic (`∂_p ∂_q H_B ≤ 0` for `p ≠ q`). -/
theorem isFerromagnetic_harmonicFKPotential : IsFerromagnetic harmonicFKPotential where
  contDiff B := by
    by_cases hpair : ∃ k : ℤ, B = {k, k + 1}
    · obtain ⟨k, rfl⟩ := hpair
      have hfn : harmonicFKPotential {k, k + 1} = fun w : ({k, k + 1} : Finset ℤ) → ℝ ↦
          (1 / 2 : ℝ) * (w ⟨k, Finset.mem_insert_self _ _⟩ -
            w ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) ^ 2 := by
        ext w; exact harmonicFKPotential_pair k w
      rw [hfn]
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({k, k + 1} : Finset ℤ) ↦ ℝ)
        ⟨k, Finset.mem_insert_self _ _⟩).contDiff (n := 2)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({k, k + 1} : Finset ℤ) ↦ ℝ)
        ⟨k + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).contDiff (n := 2)
      exact contDiff_const.mul ((h1.sub h2).pow 2)
    · push Not at hpair; rw [harmonicFKPotential_eq_zero_of_not_pair hpair]; exact contDiff_const
  secondPartial_nonpos B p q u hpq := by
    by_cases hpair : ∃ k : ℤ, B = {k, k + 1}
    · obtain ⟨k, rfl⟩ := hpair
      rw [siteSecondPartialDeriv_harmonicFK_pair]
      split_ifs with hpk hp1
      · subst hpk; rw [kroneckerDelta_int, kroneckerDelta_int]
        split_ifs <;> first | exact False.elim (hpq (by assumption)) | norm_num
      · subst hp1; rw [kroneckerDelta_int, kroneckerDelta_int]
        split_ifs <;> first | exact False.elim (hpq (by assumption)) | norm_num
      · exact le_rfl
    · push Not at hpair
      rw [siteSecondPartialDeriv_eq_zero_of_cluster_zero
        (harmonicFKPotential_eq_zero_of_not_pair hpair)]

/-- `shiftFoliation` is a strict foliation of equilibria for `harmonicFKPotential`. -/
theorem isStrictFoliation_harmonicFKPotential :
    IsStrictFoliation harmonicFKPotential shiftFoliation where
  equilibrium β := isEquilibrium_iff.mpr fun i ↦ by
    have hzero : ∀ B : Finset ℤ,
        sitePartialDeriv harmonicFKPotential B i (shiftFoliation β) = 0 := by
      intro B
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
    rw [summableEulerLagrange_iff, eulerLagrangeOp_def]
    simp_rw [hzero]
    exact ⟨summable_zero, tsum_zero⟩
  mono _ := fun _ _ h ↦ h
  tendsto_atTop _ := tendsto_id
  tendsto_atBot _ := tendsto_id
  surjective _ := Function.surjective_id
  strictMono _ := strictMono_id

/-- `shiftFoliation` is a foliation of equilibria for `harmonicFKPotential`. -/
theorem isFoliation_harmonicFKPotential :
    IsFoliation harmonicFKPotential shiftFoliation :=
  isStrictFoliation_harmonicFKPotential.toIsFoliation

/-- `harmonicFKPotential` is ferromagnetically transitive with respect to `shiftFoliation`. -/
theorem isFerromagneticTransitive_harmonicFKPotential :
    IsFerromagneticTransitive harmonicFKPotential shiftFoliation := by
  refine isFerromagneticTransitive_of_adj_int harmonicFKPotential shiftFoliation
    (fun k ↦ {k, k + 1}) (fun k ↦ Finset.mem_insert_self _ _)
    (fun k ↦ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (fun k w ↦ ?_) (fun k w ↦ ?_)
  · rw [siteSecondPartialDeriv_harmonicFK_pair]
    simp [kroneckerDelta_int, show k ≠ k + 1 by omega]
  · rw [siteSecondPartialDeriv_harmonicFK_pair]
    simp [kroneckerDelta_int, show k + 1 ≠ k by omega]

theorem harmonicFK_singleSite_sum (u : ℤ → ℝ) {S : Set ℤ} {i : ℤ} (hi : i ∈ S)
    (t : ℝ) :
    (Summable fun B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty} ↦
      harmonicFKPotential B.1 (B.1.restrict (u + t • kroneckerDelta i)) -
        harmonicFKPotential B.1 (B.1.restrict u)) ∧
    (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty},
      (harmonicFKPotential B.1 (B.1.restrict (u + t • kroneckerDelta i)) -
        harmonicFKPotential B.1 (B.1.restrict u))) =
      1 * t ^ 2 + (2 * u i - u (i - 1) - u (i + 1)) * t + 0 := by
  let f : Finset ℤ → ℝ := fun B ↦
    harmonicFKPotential B (B.restrict (u + t • kroneckerDelta i)) -
      harmonicFKPotential B (B.restrict u)
  let F : Finset (Finset ℤ) := {({i - 1, i - 1 + 1} : Finset ℤ), {i, i + 1}}
  have hSupp : ∀ B : Finset ℤ, f B ≠ 0 → ((B : Set ℤ) ∩ S).Nonempty ∧ B ∈ F := by
    intro B hne
    have hiB : i ∈ B := by
      by_contra hnot
      exact hne (by dsimp [f]; rw [restrict_add_smul_kroneckerDelta_of_notMem hnot, sub_self])
    have hpair : ∃ k : ℤ, B = {k, k + 1} := by
      by_contra hnot; push Not at hnot
      exact hne (by simp [f, harmonicFKPotential_eq_zero_of_not_pair hnot])
    obtain ⟨k, rfl⟩ := hpair
    refine ⟨⟨i, hiB, hi⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiB
    rcases hiB with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · dsimp only [F]
      rw [show k + 1 - 1 = k by omega]
      exact Finset.mem_insert_self _ _
  refine ⟨summable_inter_of_finset (f := f) F hSupp, ?_⟩
  change (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ S).Nonempty}, f B.1) = _
  rw [tsum_inter_eq_sum (f := f) F hSupp]
  have hdisj : ({i - 1, i - 1 + 1} : Finset ℤ) ≠ {i, i + 1} := fun h ↦ by
    have := pair_int_inj h; omega
  dsimp only [F]
  rw [Finset.sum_pair hdisj]
  dsimp only [f]
  rw [harmonicFKPotential_pair (i - 1), harmonicFKPotential_pair (i - 1),
    harmonicFKPotential_pair i, harmonicFKPotential_pair i]
  simp only [Finset.restrict, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kroneckerDelta_int,
    show i - 1 ≠ i by omega, show i - 1 + 1 = i by omega, show i + 1 ≠ i by omega,
    ↓reduceIte, mul_zero, mul_one, add_zero]
  ring

/-- `harmonicFKPotential` satisfies single-site coercivity (Eq. (12)) with
respect to `shiftFoliation`. -/
theorem isCoerciveInteraction_harmonicFKPotential :
    IsCoerciveInteraction harmonicFKPotential shiftFoliation := by
  rw [isCoerciveInteraction_iff]
  intro β φ _ i hi
  refine ⟨fun t ↦ (harmonicFK_singleSite_sum (shiftFoliation β + φ) hi t).1, ?_⟩
  have heq : (fun t : ℝ ↦
      ∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty},
        (harmonicFKPotential B.1 (B.1.restrict (shiftFoliation β + φ + t • kroneckerDelta i)) -
          harmonicFKPotential B.1 (B.1.restrict (shiftFoliation β + φ)))) =
      fun t : ℝ ↦ 1 * t ^ 2 +
        (2 * (shiftFoliation β + φ) i - (shiftFoliation β + φ) (i - 1) -
          (shiftFoliation β + φ) (i + 1)) * t + 0 := by
    ext t; exact (harmonicFK_singleSite_sum (shiftFoliation β + φ) hi t).2
  rw [heq]
  exact tendsto_quad_cocompact one_pos _ _

theorem harmonicFK_shiftFoliation_zero (β : ℝ) (B : Finset ℤ) :
    harmonicFKPotential B (B.restrict (shiftFoliation β)) = 0 := by
  by_cases hpair : ∃ k : ℤ, B = {k, k + 1}
  · obtain ⟨k, rfl⟩ := hpair; rw [harmonicFKPotential_pair]; simp
  · push Not at hpair; simp [harmonicFKPotential_eq_zero_of_not_pair hpair]

/-- `harmonicFKPotential` satisfies joint finite-subset coercivity with respect to
`shiftFoliation`. -/
theorem isFiniteSetCoerciveInteraction_harmonicFKPotential :
    IsFiniteSetCoerciveInteraction harmonicFKPotential shiftFoliation := by
  rw [isFiniteSetCoerciveInteraction_iff]
  intro β S
  by_cases hS : S.Nonempty
  · let E : Finset ℤ := S ∪ S.image (· - 1)
    let F : Finset (Finset ℤ) := E.image fun k ↦ ({k, k + 1} : Finset ℤ)
    have hneg : ∀ x : S → ℝ,
        -energyDiff harmonicFKPotential (extendFromFinset S x) (shiftFoliation β) (S : Set ℤ) =
          ∑ k ∈ E, (1 / 2 : ℝ) *
            (extendFromFinset S x k - extendFromFinset S x (k + 1)) ^ 2 := by
      intro x
      let φ := extendFromFinset S x
      let f : Finset ℤ → ℝ := fun B ↦
        harmonicFKPotential B (B.restrict (shiftFoliation β + φ)) -
          harmonicFKPotential B (B.restrict (shiftFoliation β))
      have hSupp : ∀ B : Finset ℤ, f B ≠ 0 → ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty ∧ B ∈ F := by
        intro B hne
        have hinter : ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty := by
          by_contra hdisj
          apply hne
          have hdisj' : ¬ ((B : Set ℤ) ∩ Function.support φ).Nonempty := fun ⟨q, hqB, hqφ⟩ ↦
            hdisj ⟨q, hqB, support_extendFromFinset_subset S x hqφ⟩
          have h0 := cluster_energy_diff_eq_zero_of_disjoint_support harmonicFKPotential
            (shiftFoliation β) (B := B) (φ := φ) hdisj'
          linarith
        have hpair : ∃ k : ℤ, B = {k, k + 1} := by
          by_contra hnot; push Not at hnot
          exact hne (by simp [f, harmonicFKPotential_eq_zero_of_not_pair hnot])
        obtain ⟨k, rfl⟩ := hpair
        refine ⟨hinter, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
        obtain ⟨q, hqB, hqS⟩ := hinter
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hqB
        rcases hqB with rfl | rfl
        · exact Finset.mem_union_left _ hqS
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k + 1, hqS, by omega⟩)
      rw [energyDiff_def, ← tsum_neg]
      have htsum : (∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty},
            -(harmonicFKPotential B.1 (B.1.restrict (shiftFoliation β)) -
              harmonicFKPotential B.1 (B.1.restrict (shiftFoliation β + φ)))) =
          ∑ B ∈ F, f B := by
        rw [← tsum_inter_eq_sum F hSupp]
        refine tsum_congr fun B ↦ ?_
        dsimp [f]; ring
      rw [htsum, Finset.sum_image (fun k₁ _ k₂ _ h ↦ pair_int_inj h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [f, φ]
      rw [harmonicFK_shiftFoliation_zero, sub_zero, harmonicFKPotential_pair]
      simp [Finset.restrict]
    rw [Filter.tendsto_atTop]
    intro M
    let I : Finset ℤ := Finset.Icc (S.min' hS) (S.max' hS)
    let C : ℝ := 2 * max M 0 + 2
    let R : ℝ := C * (I.card : ℝ)
    let K : Set (S → ℝ) := Set.pi Set.univ fun _ : S ↦ Set.Icc (-R) R
    refine Filter.mem_cocompact.mpr ⟨K, isCompact_univ_pi fun _ ↦ isCompact_Icc, fun x hxK ↦ ?_⟩
    have hnot : ∃ j : S, R < |x j| := by
      by_contra hall; push Not at hall
      exact hxK fun j _ ↦ abs_le.mp (hall j)
    obtain ⟨j, hjR⟩ := hnot
    let φ := extendFromFinset S x
    let b : ℤ := S.max' hS + 1
    have hbS : b ∉ S := fun hb ↦ by have := Finset.le_max' S b hb; omega
    have hφb : φ b = 0 := extendFromFinset_notMem x hbS
    have hφj : φ j.1 = x j := extendFromFinset_mem x j.2
    have hjb : j.1 ≤ b := by have := Finset.le_max' S j.1 j.2; omega
    have htel := telescope_int φ hjb
    rw [hφb, hφj, zero_sub] at htel
    have habs_sum : |x j| ≤ ∑ k ∈ Finset.Icc j.1 (b - 1), |φ k - φ (k + 1)| := by
      calc |x j| = |-x j| := (abs_neg _).symm
        _ = |∑ k ∈ Finset.Icc j.1 (b - 1), (φ (k + 1) - φ k)| := by rw [← htel]
        _ ≤ ∑ k ∈ Finset.Icc j.1 (b - 1), |φ (k + 1) - φ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.Icc j.1 (b - 1), |φ k - φ (k + 1)| :=
          Finset.sum_congr rfl fun k _ ↦ abs_sub_comm _ _
    have hIsub : Finset.Icc j.1 (b - 1) ⊆ I := by
      intro k hk
      simp only [Finset.mem_Icc, I, b] at hk ⊢
      have := Finset.min'_le S j.1 j.2
      omega
    have hstep : ∃ k ∈ Finset.Icc j.1 (b - 1), C < |φ k - φ (k + 1)| := by
      by_contra hle; push Not at hle
      have h1 : (∑ k ∈ Finset.Icc j.1 (b - 1), |φ k - φ (k + 1)|) ≤
          ∑ _ ∈ Finset.Icc j.1 (b - 1), C := Finset.sum_le_sum hle
      have h2 : (Finset.Icc j.1 (b - 1)).card ≤ I.card := Finset.card_le_card hIsub
      have hC0 : 0 ≤ C := by dsimp [C]; linarith [le_max_right M 0]
      have h3 : ((Finset.Icc j.1 (b - 1)).card : ℝ) * C ≤ (I.card : ℝ) * C :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) hC0
      simp only [Finset.sum_const, nsmul_eq_mul] at h1
      linarith [habs_sum, h1, h3, hjR, show (I.card : ℝ) * C = R by dsimp [R]; ring]
    obtain ⟨k, _, hkC⟩ := hstep
    have hC_pos : 0 < C := by dsimp [C]; linarith [le_max_right M 0]
    have hdiff_ne : φ k - φ (k + 1) ≠ 0 := by intro h0; rw [h0, abs_zero] at hkC; linarith
    have hkE : k ∈ E := by
      by_contra hkE
      have hkS : k ∉ S := fun h ↦ hkE (Finset.mem_union_left _ h)
      have hk1S : k + 1 ∉ S := fun h ↦ hkE (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k + 1, h, by omega⟩))
      dsimp only [φ] at hdiff_ne
      exact hdiff_ne (by rw [extendFromFinset_notMem x hkS, extendFromFinset_notMem x hk1S,
        sub_zero])
    have hle_sum : (1 / 2 : ℝ) * (φ k - φ (k + 1)) ^ 2 ≤
        ∑ k' ∈ E, (1 / 2 : ℝ) * (φ k' - φ (k' + 1)) ^ 2 :=
      Finset.single_le_sum (f := fun k' ↦ (1 / 2 : ℝ) * (φ k' - φ (k' + 1)) ^ 2)
        (fun _ _ ↦ by positivity) hkE
    change M ≤ -energyDiff harmonicFKPotential (extendFromFinset S x) (shiftFoliation β)
      (S : Set ℤ)
    rw [hneg x]
    have hM : M ≤ (1 / 2 : ℝ) * (φ k - φ (k + 1)) ^ 2 := by
      nlinarith [sq_abs (φ k - φ (k + 1)), le_max_left M 0, le_max_right M 0]
    exact hM.trans hle_sum
  · have hEmpty : IsEmpty S := ⟨fun ⟨a, ha⟩ ↦ hS ⟨a, ha⟩⟩
    have hFin : Finite (S → ℝ) := Finite.of_subsingleton
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot

/-- `harmonicFKPotential` has finite range `2`. -/
theorem isFiniteRangeInteraction_harmonicFKPotential :
    IsFiniteRangeInteraction harmonicFKPotential 2 := by
  rw [isFiniteRangeInteraction_iff]
  intro B hdiam
  refine harmonicFKPotential_eq_zero_of_not_pair fun k hB ↦ ?_
  subst hB
  linarith [diam_pair_int_le_one k]

/-- `harmonicFKPotential` satisfies `IsSummableInteraction` with respect to `shiftFoliation`. -/
theorem isSummableInteraction_harmonicFKPotential :
    IsSummableInteraction harmonicFKPotential shiftFoliation :=
  isSummableInteraction_of_finiteRange hasFiniteMetricBalls_int shiftFoliation
    isFiniteRangeInteraction_harmonicFKPotential

end HarmonicModel

section Discrepancy1A

/-- Exact cancelled energy difference at `shiftFoliation 0` on `{0}` along single-site
perturbations `t • kroneckerDelta 0`: `Γ(t • δ₀; u⁰, {0}) = -t ^ 2`. -/
theorem energyDiff_harmonicFK_single_zero (t : ℝ) :
    energyDiff harmonicFKPotential (t • kroneckerDelta (0 : ℤ)) (shiftFoliation 0)
      (({0} : Finset ℤ) : Set ℤ) = -t ^ 2 := by
  have hsum := (harmonicFK_singleSite_sum (shiftFoliation 0)
    (Finset.mem_coe.mpr (Finset.mem_singleton_self 0)) t).2
  have htsum_neg :
      -energyDiff harmonicFKPotential (t • kroneckerDelta (0 : ℤ)) (shiftFoliation 0)
        (({0} : Finset ℤ) : Set ℤ) =
      ∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ (({0} : Finset ℤ) : Set ℤ)).Nonempty},
        (harmonicFKPotential B.1 (B.1.restrict (shiftFoliation 0 + t • kroneckerDelta 0)) -
          harmonicFKPotential B.1 (B.1.restrict (shiftFoliation 0))) := by
    rw [energyDiff_def, ← tsum_neg]
    refine tsum_congr fun B ↦ by ring
  rw [← neg_inj, htsum_neg, hsum]
  simp

private theorem harmonicFK_support_single_zero {φ : ℤ → ℝ}
    (hsupp : Function.support φ ⊆ (({0} : Finset ℤ) : Set ℤ)) :
    φ = φ 0 • kroneckerDelta (0 : ℤ) := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp
  · have hk0 : φ k = 0 := by
      by_contra hne
      have hmem := hsupp hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hmem
      exact hk hmem
    simp [hk0, kroneckerDelta_int, hk]

/-- Discrepancy 1A (Proposition 8, `paper5.tex:617–619`): for `harmonicFKPotential` at `β = 0`
and `S = {0}`, the set of `energyDiff` values over perturbations supported in `{0}` is not
bounded below. -/
theorem not_bddBelow_energyDiff_harmonicFK :
    ¬ BddBelow {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0} : Finset ℤ) : Set ℤ) ∧
      energyDiff harmonicFKPotential φ (shiftFoliation 0) (({0} : Finset ℤ) : Set ℤ) = r} := by
  rintro ⟨M, hM⟩
  let t : ℝ := max (1 - M) 1
  have hmem : -t ^ 2 ∈ {r : ℝ | ∃ φ : ℤ → ℝ, Function.support φ ⊆ (({0} : Finset ℤ) : Set ℤ) ∧
      energyDiff harmonicFKPotential φ (shiftFoliation 0) (({0} : Finset ℤ) : Set ℤ) = r} :=
    ⟨t • kroneckerDelta 0,
      support_smul_kroneckerDelta_subset t 0 _ (Finset.mem_coe.mpr (Finset.mem_singleton_self 0)),
      energyDiff_harmonicFK_single_zero t⟩
  have hle : M ≤ -t ^ 2 := hM hmem
  have ht1 : 1 ≤ t := le_max_right _ _
  have htM : 1 - M ≤ t := le_max_left _ _
  nlinarith

/-- Discrepancy 1A (Proposition 8, `paper5.tex:617–619`): no perturbation supported in `{0}`
minimizes `energyDiff` for `harmonicFKPotential` at `β = 0`. -/
theorem not_exists_minimizer_energyDiff_harmonicFK :
    ¬ ∃ φStar : ℤ → ℝ, Function.support φStar ⊆ (({0} : Finset ℤ) : Set ℤ) ∧
      ∀ φ : ℤ → ℝ, Function.support φ ⊆ (({0} : Finset ℤ) : Set ℤ) →
        energyDiff harmonicFKPotential φStar (shiftFoliation 0) (({0} : Finset ℤ) : Set ℤ) ≤
          energyDiff harmonicFKPotential φ (shiftFoliation 0) (({0} : Finset ℤ) : Set ℤ) := by
  rintro ⟨φStar, _, hmin⟩
  apply not_bddBelow_energyDiff_harmonicFK
  refine ⟨energyDiff harmonicFKPotential φStar (shiftFoliation 0) (({0} : Finset ℤ) : Set ℤ), ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  exact hmin φ hφ

/-- `φStar = 0` attains the supremum (`0`) of `energyDiff` over perturbations supported in `{0}`
for `harmonicFKPotential` at `β = 0`. -/
theorem zero_maximizes_energyDiff_harmonicFK :
    Function.support (0 : ℤ → ℝ) ⊆ (({0} : Finset ℤ) : Set ℤ) ∧
      ∀ φ : ℤ → ℝ, Function.support φ ⊆ (({0} : Finset ℤ) : Set ℤ) →
        energyDiff harmonicFKPotential φ (shiftFoliation 0) (({0} : Finset ℤ) : Set ℤ) ≤
          energyDiff harmonicFKPotential 0 (shiftFoliation 0) (({0} : Finset ℤ) : Set ℤ) := by
  refine ⟨by simp, fun φ hsupp ↦ ?_⟩
  rw [harmonicFK_support_single_zero hsupp, energyDiff_harmonicFK_single_zero, energyDiff_zero]
  nlinarith [sq_nonneg (φ 0)]

end Discrepancy1A

section Discrepancy2

/-- Sites `0` and `1` lie at graph distance `1` in `ferromagneticGraph harmonicFKPotential
shiftFoliation`. -/
theorem harmonicFK_dist_zero_one :
    (ferromagneticGraph harmonicFKPotential shiftFoliation).dist 0 1 = 1 := by
  rw [ferromagneticGraph_dist_eq_one_iff_areLinkedSites isFerromagnetic_harmonicFKPotential,
    areLinkedSites_iff]
  refine ⟨by omega, {0, 0 + 1}, Finset.mem_insert_self 0 {0 + 1},
    Finset.mem_insert_of_mem (Finset.mem_singleton_self (0 + 1)), fun β φ _ ↦ ?_⟩
  rw [siteSecondPartialDeriv_harmonicFK_pair]
  simp [kroneckerDelta_int]

/-- Site `1` lies at graph distance at most `1` from `{0}` in `ferromagneticGraph
harmonicFKPotential shiftFoliation`. -/
theorem harmonicFK_distToSet_singleton_zero_one :
    distToSet (ferromagneticGraph harmonicFKPotential shiftFoliation) ({(0 : ℤ)} : Set ℤ) 1 ≤
      1 := by
  have hle := distToSet_le_dist_of_mem (ferromagneticGraph harmonicFKPotential shiftFoliation)
    (Set.mem_singleton (0 : ℤ)) 1
  rw [SimpleGraph.dist_comm, harmonicFK_dist_zero_one] at hle
  exact hle

/-- Discrepancy 2 (Proposition 11 and Proposition 12, `paper5.tex:742–752, 765–782`):
without the contact hypothesis `η iStar = 0`, all printed hypotheses of both contact propositions
hold simultaneously for `harmonicFKPotential`, `uStar = shiftFoliation 0`, and
`η = shiftFoliation 1 - shiftFoliation 0 = 1` at `iStar = 0` and `S = {0}`, yet `η 1 = 1 ≠ 0` at
distance `1`. -/
theorem contact_omitted_hypothesis_counterexample :
    let uStar : ℤ → ℝ := shiftFoliation 0
    let η : ℤ → ℝ := shiftFoliation 1 - shiftFoliation 0
    let G := ferromagneticGraph harmonicFKPotential shiftFoliation
    let S : Set ℤ := {(0 : ℤ)}
    IsFerromagnetic harmonicFKPotential ∧
    IsFerromagneticTransitive harmonicFKPotential shiftFoliation ∧
    HasUniformSegmentTailDecay harmonicFKPotential shiftFoliation η ∧
    (∀ k : ℤ, SummableEulerLagrange harmonicFKPotential k uStar ∧
      SummableEulerLagrange harmonicFKPotential k (uStar + η) ∧
      eulerLagrangeOp harmonicFKPotential k uStar = 0 ∧
      eulerLagrangeOp harmonicFKPotential k (uStar + η) = 0) ∧
    (∀ k : ℤ, 0 ≤ η k) ∧
    IsGraphConnectedSet G S ∧
    G.dist 0 1 = 1 ∧
    distToSet G S 1 ≤ 1 ∧
    η 1 = 1 ∧
    (¬ ∀ j : ℤ, G.dist 0 j = 1 → η j = 0) ∧
    (¬ ∀ j : ℤ, distToSet G S j ≤ 1 → η j = 0) := by
  dsimp only
  have hEq0 := isEquilibrium_iff.mp (isStrictFoliation_harmonicFKPotential.equilibrium 0)
  have hEq1 := isEquilibrium_iff.mp (isStrictFoliation_harmonicFKPotential.equilibrium 1)
  have hsumAdd : shiftFoliation 0 + (shiftFoliation 1 - shiftFoliation 0) = shiftFoliation 1 := by
    ext k; simp
  have hη1 : (shiftFoliation 1 - shiftFoliation 0) (1 : ℤ) = 1 := by simp
  refine ⟨isFerromagnetic_harmonicFKPotential, isFerromagneticTransitive_harmonicFKPotential,
    isSummableInteraction_harmonicFKPotential.leafDiff 1 0, fun k ↦ ?_, fun k ↦ by simp,
    isGraphConnectedSet_singleton_int _ 0, harmonicFK_dist_zero_one,
    harmonicFK_distToSet_singleton_zero_one, hη1, ?_, ?_⟩
  · rw [hsumAdd]
    exact ⟨(hEq0 k).1, (hEq1 k).1, (hEq0 k).2, (hEq1 k).2⟩
  · intro hall
    have h0 : (shiftFoliation 1 - shiftFoliation 0) (1 : ℤ) = 0 :=
      hall 1 harmonicFK_dist_zero_one
    linarith
  · intro hall
    have h0 : (shiftFoliation 1 - shiftFoliation 0) (1 : ℤ) = 0 :=
      hall 1 harmonicFK_distToSet_singleton_zero_one
    linarith

end Discrepancy2

end Papers.arxiv_1506_03582
