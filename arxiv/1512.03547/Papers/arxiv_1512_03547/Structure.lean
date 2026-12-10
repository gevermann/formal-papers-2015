module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Babai, "Graph Isomorphism in
   Quasipolynomial Time", arXiv:1512.03547 (v2), https://arxiv.org/abs/1512.03547. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_03547.Unaffected
public import Mathlib.Data.Finset.Powerset
import PaperLib.GroupTheory.Perm.JordanLiebeck
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Sections 8.4–8.5: The Main Structure Theorem

Sections 8.4–8.5 (`main.tex:5057–5223`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

## Main declarations

- `thm_altquotient_sandwich`: Theorem `thm:altquotient` (a) — for a giant representation
  `φ : G →* Sym(k)` with `9 ≤ k` and every `G`-orbit of size `≤ 2 ^ (k / 2)`, every `x : Ω`
  admits a unique subset `T(x) ⊆ Fin k` with `|T(x)| < k / 4` satisfying
  `Alt(k)_(T(x)) ≤ φ(G_x) ≤ Sym(k)_{T(x)}`.
- `standardSubset`, `standardSubset_spec`, `standardSubset_unique`, `standardSubset_smul`:
  the canonical subset `T(x)` and its `G`-equivariance `T(g • x) = (T(x)).image (φ g)`.
- `thm_altquotient_affected_iff`: Theorem `thm:altquotient` (b) — `IsAffected φ x ↔ 1 ≤ #(T x)`.
- `thm_altquotient_orbit_card`: Theorem `thm:altquotient` (c) — `#(T y) = #(T x)` on each orbit.
- `thm_altquotient_unaffected`: Theorem `thm:altquotient` (d) — `Alt(k) ≤ φ(G_(D))`.
- `thm_altquotient_johnson`: Theorem `thm:altquotient` (e) — the map `y ↦ T(y)` surjects each
  `G`-orbit onto the `t`-subsets of `Fin k`, is `G`-equivariant for the Johnson action, and has
  action kernel `φ.ker` when `1 ≤ t`.
- `thm_altquotient_block_stabilizer`: Theorem `thm:altquotient` (f) — the image under `φ` of the
  setwise stabilizer of the standard block `B = {y ∈ orbit G x | T y = T x}` equals
  `φ.range ⊓ stabilizer (Perm (Fin k)) (T x)`.
-/

public section

open Equiv Equiv.Perm Finset MulAction Pointwise

namespace Papers.arxiv_1512_03547

/-! ### Binomial bound `2 ^ (k / 2) < C(k, k / 4)` for `k ≥ 9` -/

private lemma two_pow_half_lt_choose_quarter {k : ℕ} (hk : 9 ≤ k) :
    2 ^ (k / 2) < k.choose (k / 4) := by
  -- Strong induction with base cases `9, 10, 11, 12` and step `m → m + 4`.
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h13 : n < 13
    · have : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have hm : 9 ≤ n - 4 := by omega
      have hlt : n - 4 < n := by omega
      have hih := ih (n - 4) hlt hm
      set m := n - 4
      have hn : n = m + 4 := by omega
      rw [hn]
      have hhalf : (m + 4) / 2 = m / 2 + 2 := by omega
      have hq : (m + 4) / 4 = m / 4 + 1 := by omega
      rw [hhalf, hq, pow_add]
      -- Show `4 * m.choose (m / 4) ≤ (m + 4).choose (m / 4 + 1)`.
      set r := m / 4
      have hr : 2 ≤ r := by omega
      have h4r : 4 * r ≤ m := by omega
      -- Step 1: `(m + 1) * C(m, r) = (r + 1) * C(m + 1, r + 1)`.
      have h1 : (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
        simpa [mul_comm] using Nat.add_one_mul_choose_eq m r
      -- Step 2: `C(m + 1, r + 1) ≤ C(m + 2, r + 1)` etc. Better: use Pascal's identity 3 times:
      -- `(m + 4 - (r + 1)) * C(m + 4, r + 1) = (m + 4) * C(m + 3, r + 1)`, etc.
      -- Actually, `C(m + 4, r + 1) ≥ 2 * C(m + 3, r + 1)` is false, wait:
      -- `(m + 2) * C(m + 1, r + 1) = (m + 1 - r) * C(m + 2, r + 1)`!
      -- Let's use the exact identity: `(a - b) * C(a, b) = a * C(a - 1, b)` for `b ≤ a`!
      have hstep : ∀ a b : ℕ, b ≤ a → (a + 1 - b) * (a + 1).choose b = (a + 1) * a.choose b := by
        intro a b hba
        have hsym1 : (a + 1).choose b = (a + 1).choose (a + 1 - b) :=
          (Nat.choose_symm (by omega)).symm
        have hsym2 : a.choose b = a.choose (a - b) :=
          (Nat.choose_symm hba).symm
        rw [hsym1, hsym2]
        have hsub : a + 1 - b = (a - b) + 1 := by omega
        rw [hsub]
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq a (a - b)).symm
      have h2 := hstep (m + 1) (r + 1) (by omega)
      have h3 := hstep (m + 2) (r + 1) (by omega)
      have h4 := hstep (m + 3) (r + 1) (by omega)
      have hprod :
          (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.choose r))) =
            (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (m + 4).choose (r + 1)))) := by
        have h2' : (m + 1 - r) * (m + 2).choose (r + 1) = (m + 2) * (m + 1).choose (r + 1) := by
          simpa [show m + 1 + 1 - (r + 1) = m + 1 - r by omega] using h2
        have h3' : (m + 2 - r) * (m + 3).choose (r + 1) = (m + 3) * (m + 2).choose (r + 1) := by
          simpa [show m + 2 + 1 - (r + 1) = m + 2 - r by omega] using h3
        have h4' : (m + 3 - r) * (m + 4).choose (r + 1) = (m + 4) * (m + 3).choose (r + 1) := by
          simpa [show m + 3 + 1 - (r + 1) = m + 3 - r by omega] using h4
        calc (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.choose r)))
            = (m + 4) * ((m + 3) * ((m + 2) * ((r + 1) * (m + 1).choose (r + 1)))) := by rw [h1]
          _ = (r + 1) * ((m + 4) * ((m + 3) * ((m + 2) * (m + 1).choose (r + 1)))) := by ring
          _ = (r + 1) * ((m + 4) * ((m + 3) * ((m + 1 - r) * (m + 2).choose (r + 1)))) := by
                rw [← h2']
          _ = (r + 1) * ((m + 1 - r) * ((m + 4) * ((m + 3) * (m + 2).choose (r + 1)))) := by ring
          _ = (r + 1) * ((m + 1 - r) * ((m + 4) * ((m + 2 - r) * (m + 3).choose (r + 1)))) := by
                rw [← h3']
          _ = (r + 1) * ((m + 1 - r) * ((m + 2 - r) * ((m + 4) * (m + 3).choose (r + 1)))) := by
                ring
          _ = (r + 1) *
                ((m + 1 - r) * ((m + 2 - r) * ((m + 3 - r) * (m + 4).choose (r + 1)))) := by
                rw [← h4']
          _ = (m + 3 - r) *
                ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (m + 4).choose (r + 1)))) := by ring
      have hineq :
          (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (4 * (r + 1)))) ≤
            (m + 3) * ((m + 2) * ((m + 1) * (m + 4))) := by
        apply Nat.mul_le_mul (by omega)
        apply Nat.mul_le_mul (by omega)
        apply Nat.mul_le_mul (by omega)
        omega
      have hpos : 0 < (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (r + 1))) := by
        apply Nat.mul_pos (by omega)
        apply Nat.mul_pos (by omega)
        exact Nat.mul_pos (by omega) (by omega)
      have h4le : 4 * m.choose r ≤ (m + 4).choose (r + 1) := by
        by_contra hlt'
        push Not at hlt'
        have h1' :
            (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (m + 4).choose (r + 1)))) <
            (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (4 * m.choose r)))) := by
          have : (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (r + 1))) * (m + 4).choose (r + 1) <
              (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * (r + 1))) * (4 * m.choose r) :=
            Nat.mul_lt_mul_of_pos_left hlt' hpos
          linarith
        have h2' : (m + 3 - r) * ((m + 2 - r) * ((m + 1 - r) * ((r + 1) * (4 * m.choose r)))) ≤
            (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m.choose r))) := by
          have := Nat.mul_le_mul_right (m.choose r) hineq
          linarith
        omega
      have hpow2 : 2 ^ 2 = 4 := by decide
      rw [hpow2]
      omega

/-! ### Part (a): Unique sandwiching subset `T(x)` -/

/-- **Theorem `thm:altquotient` (a) (Sandwiching subset).** Let `G` act on finite `Ω`,
`φ : G →* Perm (Fin k)` a giant representation with `9 ≤ k` and every `G`-orbit of size
`≤ 2 ^ (k / 2)`. Then for every `x : Ω`, there exists a unique subset `T : Finset (Fin k)` with
`#T < k / 4` (in fact unique among all `U` with `2 * #U < k`) such that
`Alt(k)_(T) ≤ φ(G_x) ≤ Sym(k)_T`. -/
theorem thm_altquotient_sandwich {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    ∃! T : Finset (Fin k), #T < k / 4 ∧
      alternatingGroup (Fin k) ⊓ fixingSubgroup (Perm (Fin k)) (T : Set (Fin k)) ≤
        (stabilizer G x).map φ ∧
      (stabilizer G x).map φ ≤ stabilizer (Perm (Fin k)) T := by
  have hlt_choose : ((stabilizer G x).map φ |>.subgroupOf (alternatingGroup (Fin k))).index <
      (Fintype.card (Fin k)).choose (k / 4) := by
    -- Index of `φ(G_x) ∩ Alt(k)` in `Alt(k)` is at most `|G : G_x| = |orbit G x|`.
    let H := (stabilizer G x).map φ
    -- Map `g ∈ G` to the left coset of `H ∩ Alt(k)` in `Alt(k)`? Easier:
    -- `|(H.subgroupOf Alt(k))| * index = |Alt(k)|`, and `|G : G_x| = |orbit G x|`.
    -- Actually, the subgroup `G₁ = φ⁻¹(Alt(k))` maps surjectively onto `Alt(k)`!
    let G₁ : Subgroup G := (alternatingGroup (Fin k)).comap φ
    let φ₁ : G₁ →* alternatingGroup (Fin k) :=
      { toFun := fun g ↦ ⟨φ g.1, g.2⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun a b ↦ Subtype.ext (map_mul φ a.1 b.1) }
    have hφ₁_surj : Function.Surjective φ₁ := fun y ↦ by
      obtain ⟨g, hg⟩ : (y : Perm (Fin k)) ∈ φ.range := (isGiantRep_iff.mp hgiant) y.2
      exact ⟨⟨g, by change φ g ∈ alternatingGroup (Fin k); rw [hg]; exact y.2⟩, Subtype.ext hg⟩
    -- `(stabilizer G₁ x).map φ₁ ≤ H.subgroupOf (alternatingGroup (Fin k))`.
    have hle_sub : (stabilizer G₁ x).map φ₁ ≤ H.subgroupOf (alternatingGroup (Fin k)) := by
      rintro σ ⟨g, hg, rfl⟩
      exact ⟨g.1, hg, rfl⟩
    -- Surjection `G₁ ⧸ stabilizer G₁ x → alternatingGroup (Fin k) ⧸ H.subgroupOf Alt(k)`.
    have hidx_le : (H.subgroupOf (alternatingGroup (Fin k))).index ≤ (stabilizer G₁ x).index := by
      let f : G₁ ⧸ stabilizer G₁ x →
          alternatingGroup (Fin k) ⧸ H.subgroupOf (alternatingGroup (Fin k)) :=
        Quotient.lift (fun g : G₁ ↦ QuotientGroup.mk (φ₁ g)) fun g₁ g₂ h12 ↦ by
          have hmem : g₁⁻¹ * g₂ ∈ stabilizer G₁ x := QuotientGroup.leftRel_apply.mp h12
          rw [QuotientGroup.eq]
          rw [← map_inv, ← map_mul]
          exact hle_sub ⟨g₁⁻¹ * g₂, hmem, rfl⟩
      have hfsurj : Function.Surjective f := fun q ↦ by
        obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨g, rfl⟩ := hφ₁_surj σ
        exact ⟨QuotientGroup.mk g, rfl⟩
      have : Finite (G₁ ⧸ stabilizer G₁ x) :=
        Finite.of_equiv (orbit G₁ x) (MulAction.orbitEquivQuotientStabilizer G₁ x)
      exact Nat.card_le_card_of_surjective f hfsurj
    have horb1_le : (stabilizer G₁ x).index ≤ Nat.card (orbit G x) := by
      have h1 : (stabilizer G₁ x).index = Nat.card (orbit G₁ x) :=
        (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G₁ x)).symm
      rw [h1]
      exact Nat.card_le_card_of_injective
        (fun y : orbit G₁ x ↦ ⟨y.1, by obtain ⟨g, hg⟩ := y.2; exact ⟨g.1, hg⟩⟩)
        fun y₁ y₂ h ↦ Subtype.ext (congrArg (fun z : orbit G x ↦ z.1) h)
    have hbin := two_pow_half_lt_choose_quarter hk
    have horbx := horb x
    simp only [Fintype.card_fin]
    change (H.subgroupOf (alternatingGroup (Fin k))).index < k.choose (k / 4)
    omega
  obtain ⟨T, hTlt, hTfix, hTstab⟩ := PaperLib.Equiv.Perm.jordanLiebeck_smallIndex
    (Ω := Fin k) (by simp; omega) (by omega) (by simp; omega)
    ((stabilizer G x).map φ) hlt_choose
  refine ⟨T, ⟨hTlt, hTfix, hTstab⟩, fun U ⟨hUlt, hUfix, hUstab⟩ ↦ ?_⟩
  have h1 : U ⊆ T := obs_unique (by simp; omega) (by simp; omega) (by simp; omega)
    (hTfix.trans hUstab)
  have h2 : T ⊆ U := obs_unique (by simp; omega) (by simp; omega) (by simp; omega)
    (hUfix.trans hTstab)
  exact Finset.Subset.antisymm h1 h2

/-- The canonical unique sandwiching subset `T(x) ⊆ Fin k` from Theorem `thm:altquotient` (a). -/
noncomputable def standardSubset {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) : Finset (Fin k) :=
  Classical.choose (thm_altquotient_sandwich hk horb φ hgiant x)

/-- Specification of `standardSubset`: `#(T x) < k / 4` and
`Alt(k)_(T x) ≤ φ(G_x) ≤ Sym(k)_{T x}`. -/
theorem standardSubset_spec {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    #(standardSubset hk horb φ hgiant x) < k / 4 ∧
      alternatingGroup (Fin k) ⊓
          fixingSubgroup (Perm (Fin k)) (standardSubset hk horb φ hgiant x : Set (Fin k)) ≤
        (stabilizer G x).map φ ∧
      (stabilizer G x).map φ ≤ stabilizer (Perm (Fin k)) (standardSubset hk horb φ hgiant x) :=
  (Classical.choose_spec (thm_altquotient_sandwich hk horb φ hgiant x)).1

/-- Uniqueness of `standardSubset` among all subsets `U` with `2 * #U < k`. -/
theorem standardSubset_unique {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) {U : Finset (Fin k)}
    (hUlt : 2 * #U < k)
    (hUfix : alternatingGroup (Fin k) ⊓ fixingSubgroup (Perm (Fin k)) (U : Set (Fin k)) ≤
      (stabilizer G x).map φ)
    (hUstab : (stabilizer G x).map φ ≤ stabilizer (Perm (Fin k)) U) :
    U = standardSubset hk horb φ hgiant x := by
  obtain ⟨hTlt, hTfix, hTstab⟩ := standardSubset_spec hk horb φ hgiant x
  have h1 : U ⊆ standardSubset hk horb φ hgiant x :=
    obs_unique (by simp; omega) (by simp; omega) (by simp; omega) (hTfix.trans hUstab)
  have h2 : standardSubset hk horb φ hgiant x ⊆ U :=
    obs_unique (by simp; omega) (by simp; omega) (by simp; omega) (hUfix.trans hTstab)
  exact Finset.Subset.antisymm h1 h2

/-- **Equation `eq:conjugates` (`G`-equivariance of `T(x)`).**
For every `g : G` and `x : Ω`, `T(g • x) = (T(x)).image (φ g)`. -/
theorem standardSubset_smul {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (g : G) (x : Ω) :
    standardSubset hk horb φ hgiant (g • x) =
      (standardSubset hk horb φ hgiant x).image (φ g) := by
  symm
  refine standardSubset_unique hk horb φ hgiant (g • x) ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ (φ g).injective]
    have hlt := (standardSubset_spec hk horb φ hgiant x).1
    omega
  · intro σ ⟨hσalt, hσfix⟩
    have hconj_alt : (φ g)⁻¹ * σ * φ g ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, mem_alternatingGroup.mp hσalt]
      simp
    have hconj_fix : (φ g)⁻¹ * σ * φ g ∈
        fixingSubgroup (Perm (Fin k)) (standardSubset hk horb φ hgiant x : Set (Fin k)) := by
      have hσfix' : σ ∈ fixingSubgroup (Perm (Fin k))
          ((standardSubset hk horb φ hgiant x).image (φ g) : Set (Fin k)) := hσfix
      rw [mem_fixingSubgroup_iff] at hσfix' ⊢
      intro i hi
      have hgi : φ g i ∈ ((standardSubset hk horb φ hgiant x).image (φ g) : Set (Fin k)) := by
        simp only [Finset.mem_coe, Finset.mem_image]
        exact ⟨i, hi, rfl⟩
      have hfix := hσfix' (φ g i) hgi
      change ((φ g)⁻¹ * σ * φ g) i = i
      simp only [Perm.mul_apply]
      rw [show σ (φ g i) = φ g i from hfix]
      simp
    obtain ⟨h, hh, hφh⟩ :=
      (standardSubset_spec hk horb φ hgiant x).2.1 ⟨hconj_alt, hconj_fix⟩
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · change (g * h * g⁻¹) • (g • x) = g • x
      have hh' : h • x = x := hh
      calc (g * h * g⁻¹) • (g • x) = g • (h • (g⁻¹ • (g • x))) := by simp [mul_smul]
        _ = g • (h • x) := by rw [inv_smul_smul]
        _ = g • x := by rw [hh']
    · rw [map_mul, map_mul, map_inv, hφh]
      group
  · rintro σ ⟨h, hh, rfl⟩
    have hconj_mem : g⁻¹ * h * g ∈ stabilizer G x := by
      change (g⁻¹ * h * g) • x = x
      have hh' : h • (g • x) = g • x := hh
      calc (g⁻¹ * h * g) • x = g⁻¹ • (h • (g • x)) := by simp [mul_smul]
        _ = g⁻¹ • (g • x) := by rw [hh']
        _ = x := inv_smul_smul g x
    have hstab_x : φ (g⁻¹ * h * g) ∈
        stabilizer (Perm (Fin k)) (standardSubset hk horb φ hgiant x) :=
      (standardSubset_spec hk horb φ hgiant x).2.2 ⟨g⁻¹ * h * g, hconj_mem, rfl⟩
    rw [mem_stabilizer_iff] at hstab_x ⊢
    change ((standardSubset hk horb φ hgiant x).image (φ g)).image (φ h) =
      (standardSubset hk horb φ hgiant x).image (φ g)
    rw [Finset.image_image]
    have hcomp : (φ h ∘ φ g : Fin k → Fin k) = φ g ∘ φ (g⁻¹ * h * g) := by
      ext i
      simp [map_mul, map_inv]
    rw [hcomp, ← Finset.image_image]
    have hstab_img : (standardSubset hk horb φ hgiant x).image (φ (g⁻¹ * h * g)) =
        standardSubset hk horb φ hgiant x := hstab_x
    rw [hstab_img]

/-! ### Parts (b), (c), (d): Affectedness, Orbit Cardinality, and Unaffected Stabilizer -/

/-- **Theorem `thm:altquotient` (b).** `x ∈ Ω` is affected by `φ` iff `1 ≤ #(T x)`. -/
theorem thm_altquotient_affected_iff {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    IsAffected φ x ↔ 1 ≤ #(standardSubset hk horb φ hgiant x) := by
  obtain ⟨hTlt, hTfix, hTstab⟩ := standardSubset_spec hk horb φ hgiant x
  rw [isAffected_iff]
  constructor
  · intro haff
    by_contra h0
    have hemp : standardSubset hk horb φ hgiant x = ∅ := Finset.card_eq_zero.mp (by omega)
    apply haff
    intro σ hσ
    apply hTfix
    refine ⟨hσ, ?_⟩
    rw [hemp, Finset.coe_empty]
    exact (mem_fixingSubgroup_iff (Perm (Fin k))).mpr fun _ h ↦ absurd h (Set.notMem_empty _)
  · intro hpos hle
    -- `Alt(k) ≤ φ(G_x) ≤ Sym(k)_{T x}` with `1 ≤ #T < k / 4` contradicts transitivity of `Alt(k)`.
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #(standardSubset hk horb φ hgiant x))
    have hcomp_pos : 2 ≤ #(standardSubset hk horb φ hgiant x)ᶜ := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨b, hb, c, hc, hbc⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < #(standardSubset hk horb φ hgiant x)ᶜ)
    rw [Finset.mem_compl] at hb hc
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
    let σ : Perm (Fin k) := Equiv.swap a b * Equiv.swap b c
    have hσalt : σ ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hbc]
      decide
    have hσstab : σ ∈ stabilizer (Perm (Fin k)) (standardSubset hk horb φ hgiant x) :=
      hTstab (hle hσalt)
    rw [mem_stabilizer_iff] at hσstab
    have hσa : σ a ∈ standardSubset hk horb φ hgiant x := by
      have : σ a ∈ (standardSubset hk horb φ hgiant x).image σ :=
        Finset.mem_image_of_mem σ ha
      exact hσstab ▸ this
    have hval : σ a = b := by
      simp [σ, Perm.mul_apply, Equiv.swap_apply_def, hab, hac]
    exact hb (hval ▸ hσa)

/-- **Theorem `thm:altquotient` (c).** For every `y` in the `G`-orbit of `x`, `#(T y) = #(T x)`. -/
theorem thm_altquotient_orbit_card {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) {x y : Ω} (hy : y ∈ orbit G x) :
    #(standardSubset hk horb φ hgiant y) = #(standardSubset hk horb φ hgiant x) := by
  obtain ⟨g, rfl⟩ := hy
  rw [standardSubset_smul hk horb φ hgiant g x, Finset.card_image_of_injective _ (φ g).injective]

/-- **Theorem `thm:altquotient` (d).** The pointwise stabilizer of the unaffected set still maps
onto `Alt(k)`. -/
theorem thm_altquotient_unaffected {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [Finite Ω] {k : ℕ} (hk : 9 ≤ k)
    (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) :
    alternatingGroup (Fin k) ≤ (fixingSubgroup G {x : Ω | ¬ IsAffected φ x}).map φ := by
  refine thm_unaffected hk (fun x ↦ ?_) φ hgiant
  have h1 : k / 2 < k - 2 := by omega
  have h2 : 2 ^ (k / 2) < 2 ^ (k - 2) := Nat.pow_lt_pow_right (by decide) h1
  exact lt_of_le_of_lt (horb x) h2

/-! ### Parts (e) and (f): Johnson Action on Standard Blocks and Block Stabilizers -/

/-- `Alt(k)` acts transitively on `t`-subsets of `Fin k` whenever `t + 2 ≤ k`. -/
private lemma alternating_transitive_powersetCard {k t : ℕ} (ht : t + 2 ≤ k)
    (S₁ S₂ : Finset (Fin k)) (hS₁ : #S₁ = t) (hS₂ : #S₂ = t) :
    ∃ σ ∈ alternatingGroup (Fin k), S₁.image σ = S₂ := by
  -- First pick any `τ : Perm (Fin k)` sending `S₁` to `S₂`.
  have hcompl : #S₁ᶜ = #S₂ᶜ := by rw [Finset.card_compl, Finset.card_compl, hS₁, hS₂]
  have eS : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simp [hS₁, hS₂])
  have eC : (S₁ᶜ : Finset (Fin k)) ≃ (S₂ᶜ : Finset (Fin k)) :=
    Fintype.equivOfCardEq (by simp [hS₁, hS₂])
  classical
  let τ : Perm (Fin k) :=
    { toFun := fun i ↦ if h : i ∈ S₁ then (eS ⟨i, h⟩).1 else (eC ⟨i, Finset.mem_compl.mpr h⟩).1
      invFun := fun j ↦
        if h : j ∈ S₂ then (eS.symm ⟨j, h⟩).1 else (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).1
      left_inv := fun i ↦ by
        by_cases h : i ∈ S₁
        · have h2 : (eS ⟨i, h⟩).1 ∈ S₂ := (eS ⟨i, h⟩).2
          simp [h, h2]
        · have h2 : (eC ⟨i, Finset.mem_compl.mpr h⟩).1 ∉ S₂ :=
            Finset.mem_compl.mp (eC ⟨i, Finset.mem_compl.mpr h⟩).2
          simp [h, h2]
      right_inv := fun j ↦ by
        by_cases h : j ∈ S₂
        · have h1 : (eS.symm ⟨j, h⟩).1 ∈ S₁ := (eS.symm ⟨j, h⟩).2
          simp [h, h1]
        · have h1 : (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ S₁ :=
            Finset.mem_compl.mp (eC.symm ⟨j, Finset.mem_compl.mpr h⟩).2
          simp [h, h1] }
  have hτimg : S₁.image τ = S₂ := by
    ext j
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp [τ, hi, (eS ⟨i, hi⟩).2]
    · intro hj
      refine ⟨(eS.symm ⟨j, hj⟩).1, (eS.symm ⟨j, hj⟩).2, ?_⟩
      simp [τ, (eS.symm ⟨j, hj⟩).2]
  by_cases hsign : Perm.sign τ = 1
  · exact ⟨τ, mem_alternatingGroup.mpr hsign, hτimg⟩
  · -- Multiply by a transposition inside `S₂ᶜ` (which has size `k - t ≥ 2`).
    have hc2 : 2 ≤ #S₂ᶜ := by rw [Finset.card_compl, Fintype.card_fin, hS₂]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #S₂ᶜ)
    rw [Finset.mem_compl] at hu hv
    refine ⟨Equiv.swap u v * τ, ?_, ?_⟩
    · rw [mem_alternatingGroup, map_mul, sign_swap huv]
      rcases Int.units_eq_one_or (Perm.sign τ) with h1 | hm1
      · exact absurd h1 hsign
      · rw [hm1]; decide
    · rw [← hτimg]
      ext j
      simp only [Finset.mem_image, Perm.mul_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hτi : τ i ∈ S₂ := hτimg ▸ Finset.mem_image_of_mem τ hi
        have hne1 : τ i ≠ u := fun h ↦ hu (h ▸ hτi)
        have hne2 : τ i ≠ v := fun h ↦ hv (h ▸ hτi)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have hτi : τ i ∈ S₂ := hτimg ▸ Finset.mem_image_of_mem τ hi
        have hne1 : τ i ≠ u := fun h ↦ hu (h ▸ hτi)
        have hne2 : τ i ≠ v := fun h ↦ hv (h ▸ hτi)
        exact ⟨i, hi, by rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]⟩

/-- **Theorem `thm:altquotient` (e) (Johnson group action on standard blocks).**
For every orbit `Δ = orbit G x` with `t = #(T x)`:
1. The map `y ↦ T y` maps `Δ` surjectively onto `(univ : Finset (Fin k)).powersetCard t` (of
   cardinality `k.choose t`), intertwining the `G`-action with `S ↦ S.image (φ g)`.
2. If `1 ≤ t`, then the kernel of the `G`-action on the standard blocks in `Δ` equals `φ.ker`. -/
theorem thm_altquotient_johnson {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    (∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard #(standardSubset hk horb φ hgiant x),
        ∃ y ∈ orbit G x, standardSubset hk horb φ hgiant y = S) ∧
    (1 ≤ #(standardSubset hk horb φ hgiant x) →
      ∀ g : G, (∀ y ∈ orbit G x,
        standardSubset hk horb φ hgiant (g • y) = standardSubset hk horb φ hgiant y) ↔
          g ∈ φ.ker) := by
  set T₀ := standardSubset hk horb φ hgiant x
  have hT₀lt : #T₀ < k / 4 := (standardSubset_spec hk horb φ hgiant x).1
  refine ⟨fun S hS ↦ ?_, fun htpos g ↦ ?_⟩
  · rw [Finset.mem_powersetCard] at hS
    obtain ⟨σ, hσalt, hσimg⟩ := alternating_transitive_powersetCard (by omega) T₀ S rfl hS.2
    obtain ⟨g, hφg⟩ := (isGiantRep_iff.mp hgiant) hσalt
    refine ⟨g • x, mem_orbit x g, ?_⟩
    rw [standardSubset_smul hk horb φ hgiant g x, hφg, hσimg]
  · constructor
    · intro hfix
      -- `φ g` fixes every `#T₀`-subset of `Fin k`, so `φ g = 1` (since `1 ≤ #T₀ < k / 4 < k`).
      change φ g = 1
      ext i
      by_contra hne
      -- Pick a `#T₀`-subset `S` containing `i` and not containing `φ g i`.
      have hcard_rest : #T₀ - 1 ≤ #(({i, φ g i} : Finset (Fin k))ᶜ) := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hle2 : #({i, φ g i} : Finset (Fin k)) ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcard_rest
      have hiR : i ∉ R := fun h ↦ by
        have := hRsub h; simp at this
      have hgiR : φ g i ∉ R := fun h ↦ by
        have := hRsub h; simp at this
      let S : Finset (Fin k) := insert i R
      have hScard : #S = #T₀ := by
        rw [Finset.card_insert_of_notMem hiR, hRcard]; omega
      have hSmem : S ∈ (Finset.univ : Finset (Fin k)).powersetCard #T₀ :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
      obtain ⟨σ, hσalt, hσimg⟩ := alternating_transitive_powersetCard (by omega) T₀ S rfl hScard
      obtain ⟨h, hφh⟩ := (isGiantRep_iff.mp hgiant) hσalt
      have hy : h • x ∈ orbit G x := mem_orbit x h
      have hTy : standardSubset hk horb φ hgiant (h • x) = S := by
        rw [standardSubset_smul hk horb φ hgiant h x, hφh, hσimg]
      have hSfix : S.image (φ g) = S := by
        have := hfix (h • x) hy
        rw [standardSubset_smul hk horb φ hgiant g (h • x), hTy] at this
        exact this
      have hgiS : φ g i ∈ S := hSfix ▸ Finset.mem_image_of_mem (φ g) (Finset.mem_insert_self i R)
      rcases Finset.mem_insert.mp hgiS with heq | hmemR
      · exact hne (congrArg Fin.val heq)
      · exact hgiR hmemR
    · intro hker y _
      rw [standardSubset_smul hk horb φ hgiant g y, show φ g = 1 from hker]
      simp

/-- **Theorem `thm:altquotient` (f) (Standard block stabilizer).**
For the standard block `B = {y ∈ orbit G x | T y = T x}`, the image under `φ` of the setwise
stabilizer of `B` equals `φ.range ⊓ stabilizer (Perm (Fin k)) (T x)`. -/
theorem thm_altquotient_block_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {k : ℕ} (hk : 9 ≤ k) (horb : ∀ x : Ω, Nat.card (orbit G x) ≤ 2 ^ (k / 2))
    (φ : G →* Perm (Fin k)) (hgiant : IsGiantRep φ) (x : Ω) :
    (stabilizer G ({y : Ω | y ∈ orbit G x ∧
        standardSubset hk horb φ hgiant y = standardSubset hk horb φ hgiant x} : Set Ω)).map φ =
      φ.range ⊓ stabilizer (Perm (Fin k)) (standardSubset hk horb φ hgiant x) := by
  set T₀ := standardSubset hk horb φ hgiant x
  set B : Set Ω := {y : Ω | y ∈ orbit G x ∧ standardSubset hk horb φ hgiant y = T₀}
  ext σ
  simp only [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    have hxB : x ∈ B := ⟨mem_orbit_self x, rfl⟩
    have hgxB : g • x ∈ B := by
      have hmem : g • x ∈ g • B := Set.smul_mem_smul_set hxB
      rwa [mem_stabilizer_iff.mp hg] at hmem
    rw [mem_stabilizer_iff]
    change T₀.image (φ g) = T₀
    rw [← standardSubset_smul hk horb φ hgiant g x]
    exact hgxB.2
  · rintro ⟨⟨g, rfl⟩, hstab⟩
    refine ⟨g, ?_, rfl⟩
    rw [mem_stabilizer_iff]
    ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem]
    have himg : T₀.image (φ g) = T₀ := hstab
    have hinv_img : T₀.image (φ g⁻¹) = T₀ := by
      rw [map_inv]
      ext i
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : j ∈ T₀.image (φ g) := himg.symm ▸ hj
        obtain ⟨l, hl, hlj⟩ := Finset.mem_image.mp hj'
        simpa [← hlj] using hl
      · intro hi
        exact ⟨φ g i, himg ▸ Finset.mem_image_of_mem (φ g) hi, by simp⟩
    constructor
    · rintro ⟨hyorb, hyT⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨h, hh⟩ := hyorb
        dsimp at hh
        exact ⟨g * h, by dsimp; rw [mul_smul, hh, smul_inv_smul]⟩
      · have := standardSubset_smul hk horb φ hgiant g (g⁻¹ • y)
        rw [smul_inv_smul, hyT, himg] at this
        exact this
    · rintro ⟨hyorb, hyT⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨h, hh⟩ := hyorb
        dsimp at hh
        exact ⟨g⁻¹ * h, by dsimp; rw [mul_smul, hh]⟩
      · rw [standardSubset_smul hk horb φ hgiant g⁻¹ y, hyT, hinv_img]

end Papers.arxiv_1512_03547
