/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, "Quadratic polynomials of small
   modulus cannot represent OR", arXiv:1509.08896, https://arxiv.org/abs/1509.08896. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1509_08896.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import PaperLib.LinearAlgebra.Matrix.SmithNormalForm

/-!
# Linear algebra over `ℤ_m` (Appendix A)

This module proves the Appendix A results of Holden Lee, *"Quadratic polynomials of small modulus
cannot represent OR"* (`arXiv:1509.08896`), together with structural prime-power rank lemmas used
in Sections 4 and 5:

* **Proposition A.2** (`rowSpace_equiv_colSpace`, `matrixRowRank_eq_matrixRank`): over any `ZMod m`,
  the row space and column space of a matrix are isomorphic via rectangular integer Smith normal
  form (`PaperLib.LinearAlgebra.Matrix.SmithNormalForm.exists_rect_smith_normal_form`).
* **Proposition A.3** (`exists_spanning_rows_of_primePow`, `exists_fullRank_submatrix_of_primePow`,
  `pr:fullrank`): over a prime power `ZMod (p ^ α)`, a matrix of rank `r` has `r` rows spanning its
  row space and an `r × r` submatrix of rank `r`.
* **Subset-row rank corollary** (`matrixRank_submatrix_rows_of_fullRank`): any `t` rows of an
  `r × r` rank-`r` matrix over `ZMod (p ^ α)` have rank `t`.
* **Symmetric factorization** (`symm_eq_mul_submatrix_mul_transpose`): any symmetric matrix `A` of
  rank `r` over `ZMod (p ^ α)` satisfies `A = P * A_{I, I} * Pᵀ` for a rank-`r` subset `I` of size
  `r`.
* **Proposition A.4** (`polyRank_quadForm_eq_matrixRank`, `pr:rr`): for any symmetric matrix `A`
  over an odd prime power `ZMod (p ^ α)` (`p ≠ 2`), `polyRank (quadForm A) = matrixRank A`; for
  arbitrary prime powers (including `p = 2`), `matrixRank (2 • A) ≤ polyRank (quadForm A)` and
  `polyRank (quadForm A) ≤ matrixRank A`, together with the compiling counterexample
  `propA4_even_counterexample` showing `polyRank (2 x₀² + 2 x₁²) = 1 < 2 = matrixRank (diag(2, 2))`
  over `ZMod 4`.
-/

public section

namespace Papers.arxiv_1509_08896

open Finset
open scoped DirectSum Matrix

/-! ### 1. Finite `p`-group theory via `Nat.card` -/

/-- Every modulus `m i` in a cyclic decomposition of a finite abelian group is nonzero. -/
private lemma cyclicDecomp_mod_ne_zero {G : Type*} [AddCommGroup G] [Finite G] {r : ℕ}
    {m : Fin r → ℕ} (e : G ≃+ ∀ i : Fin r, ZMod (m i)) (i : Fin r) : m i ≠ 0 := by
  classical
  intro h0
  have : Finite (∀ j : Fin r, ZMod (m j)) := Finite.of_equiv G e.toEquiv
  have hinj : Function.Injective (fun z : ZMod (m i) => Pi.single (M := fun j => ZMod (m j)) i z) :=
    Pi.single_injective (M := fun j => ZMod (m j)) i
  have hfin : Finite (ZMod (m i)) := Finite.of_injective _ hinj
  rw [h0] at hfin
  exact @not_finite ℤ _ hfin

/-- The `p`-torsion subgroup `{x : G | p • x = 0}` of an additive abelian group `G`. -/
@[expose] def pTorsion (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (AddMonoidHom.mk' (fun x : G => p • x) (fun x y => nsmul_add x y p)).ker

/-- The `p`-multiple subgroup `{p • x | x : G}` of an additive abelian group `G`. -/
@[expose] def pMultiples (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (AddMonoidHom.mk' (fun x : G => p • x) (fun x y => nsmul_add x y p)).range

/-- Cardinality of the `p`-torsion `{x : ZMod d // p • x = 0}` for prime `p` and `d ≠ 0`. -/
private lemma natCard_pTorsion_zmod {p d : ℕ} (hp : p.Prime) [NeZero d] :
    Nat.card (pTorsion p (ZMod d)) = if p ∣ d then p else 1 := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  split_ifs with hpd
  · rcases hpd with ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith [hp.pos]
    let f : Fin p → pTorsion p (ZMod d) := fun k =>
      ⟨((k.val * q : ℕ) : ZMod d), by
        change p • ((k.val * q : ℕ) : ZMod d) = 0
        rw [nsmul_eq_mul, ← Nat.cast_mul]
        have hmul : p * (k.val * q) = k.val * d := by rw [hq]; ring
        rw [hmul, Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro a b hab
        have hval := congrArg (fun z : pTorsion p (ZMod d) => z.1.val) hab
        dsimp only [f] at hval
        rw [ZMod.val_natCast_of_lt (by nlinarith [a.isLt, hq]),
            ZMod.val_natCast_of_lt (by nlinarith [b.isLt, hq])] at hval
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos hval)
      · rintro ⟨x, hx⟩
        have hx' : p • x = 0 := hx
        have hdvd : d ∣ p * x.val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
          simpa [nsmul_eq_mul] using hx'
        have hqdvd : q ∣ x.val := by
          have hdvd' : p * q ∣ p * x.val := hq ▸ hdvd
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
        rcases hqdvd with ⟨k, hk⟩
        have hklt : k < p := by
          have hxlt : x.val < p * q := hq ▸ ZMod.val_lt x
          rw [hk] at hxlt
          nlinarith [hq_pos]
        refine ⟨⟨k, hklt⟩, Subtype.ext ?_⟩
        dsimp only [f]
        rw [mul_comm, ← hk, ZMod.natCast_zmod_val]
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
  · have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
    have huniq : Unique (pTorsion p (ZMod d)) :=
      { default := ⟨0, by change p • (0 : ZMod d) = 0; simp⟩
        uniq := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          have hx' : p • x = 0 := hx
          have hdvd : d ∣ p * x.val := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
            simpa [nsmul_eq_mul] using hx'
          have hdx : d ∣ x.val := hcop.symm.dvd_of_dvd_mul_left hdvd
          have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdx (ZMod.val_lt x)
          change x = 0
          rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero] }
    exact Nat.card_unique

private lemma natCard_pTorsion_pi_zmod {p r : ℕ} (hp : p.Prime) (m : Fin r → ℕ)
    (hm : ∀ i, m i ≠ 0) :
    Nat.card (pTorsion p (∀ i : Fin r, ZMod (m i))) =
      ∏ i : Fin r, if p ∣ m i then p else 1 := by
  classical
  have : ∀ i, NeZero (m i) := fun i => ⟨hm i⟩
  let e : pTorsion p (∀ i : Fin r, ZMod (m i)) ≃ ∀ i : Fin r, pTorsion p (ZMod (m i)) :=
    { toFun := fun ⟨f, hf⟩ i => ⟨f i, congrFun hf i⟩
      invFun := fun g => ⟨fun i => (g i).1, funext fun i => (g i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => natCard_pTorsion_zmod hp

private lemma natCard_pTorsion_congr {p : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) :
    Nat.card (pTorsion p G) = Nat.card (pTorsion p H) := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by
        change p • e x = 0
        rw [← map_nsmul, show p • x = 0 from hx, map_zero]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by
        change p • e.symm y = 0
        rw [← map_nsmul, show p • y = 0 from hy, map_zero]⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }

/-- For any finite abelian `p`-group `G` (annihilated by `p ^ α`),
`Nat.card (pTorsion p G) = p ^ groupRank G`. -/
theorem natCard_pTorsion_eq_pow_groupRank {p α : ℕ} (hp : p.Prime) {G : Type*} [AddCommGroup G]
    [Finite G] (hG : ∀ x : G, (p ^ α) • x = 0) :
    Nat.card (pTorsion p G) = p ^ groupRank G := by
  classical
  have hle : Nat.card (pTorsion p G) ≤ p ^ groupRank G := by
    obtain ⟨m, ⟨e⟩⟩ := hasCyclicDecomp_groupRank G
    have hm : ∀ i, m i ≠ 0 := fun i => cyclicDecomp_mod_ne_zero e i
    rw [natCard_pTorsion_congr e, natCard_pTorsion_pi_zmod hp m hm]
    calc
      ∏ i : Fin (groupRank G), (if p ∣ m i then p else 1)
          ≤ ∏ _i : Fin (groupRank G), p :=
        Finset.prod_le_prod fun i _ => by
          split_ifs <;> [exact le_rfl; exact hp.one_lt.le]
      _ = p ^ groupRank G := by simp
  obtain ⟨ι, hι, n, hn_gt, ⟨e0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m : Fin (Fintype.card ι) → ℕ := fun j => n (eFin.symm j)
  have hm_gt : ∀ j, 1 < m j := fun j => hn_gt (eFin.symm j)
  have hm_ne : ∀ j, m j ≠ 0 := fun j => by have := hm_gt j; omega
  let eqv : (⨁ i : ι, ZMod (n i)) ≃ (∀ j : Fin (Fintype.card ι), ZMod (m j)) :=
    DFinsupp.equivFunOnFintype.trans (Equiv.piCongrLeft (fun i : ι => ZMod (n i)) eFin.symm).symm
  let e12 : (⨁ i : ι, ZMod (n i)) ≃+ (∀ j : Fin (Fintype.card ι), ZMod (m j)) :=
    { toFun := eqv
      invFun := eqv.symm
      left_inv := eqv.left_inv
      right_inv := eqv.right_inv
      map_add' := fun f g => funext fun j => by
        change (DFinsupp.equivFunOnFintype (f + g)) (eFin.symm j) =
          (DFinsupp.equivFunOnFintype f) (eFin.symm j) +
            (DFinsupp.equivFunOnFintype g) (eFin.symm j)
        rfl }
  let e : G ≃+ ∀ j : Fin (Fintype.card ι), ZMod (m j) := e0.trans e12
  have hp_dvd : ∀ j, p ∣ m j := by
    intro j
    let u : ∀ k : Fin (Fintype.card ι), ZMod (m k) :=
      Pi.single (M := fun k => ZMod (m k)) j (1 : ZMod (m j))
    have h1 : (p ^ α) • u = 0 := by
      have hx := hG (e.symm u)
      have := congrArg e hx
      rw [map_nsmul, e.apply_symm_apply, map_zero] at this
      exact this
    have hcoord := congrFun h1 j
    simp only [u, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, nsmul_eq_mul, mul_one] at hcoord
    have hdvd : m j ∣ p ^ α := (ZMod.natCast_eq_zero_iff (p ^ α) (m j)).mp hcoord
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, _, hmk⟩
    have hk : k ≠ 0 := by
      intro hk0; rw [hk0, pow_zero] at hmk; have := hm_gt j; omega
    rw [hmk]
    exact dvd_pow_self p hk
  have hcard_eq : Nat.card (pTorsion p G) = p ^ Fintype.card ι := by
    rw [natCard_pTorsion_congr e, natCard_pTorsion_pi_zmod hp m hm_ne]
    simp [hp_dvd]
  have hr_le : groupRank G ≤ Fintype.card ι := groupRank_le_of_hasCyclicDecomp ⟨m, ⟨e⟩⟩
  have hge : p ^ groupRank G ≤ Nat.card (pTorsion p G) := by
    rw [hcard_eq]
    exact Nat.pow_le_pow_right hp.pos hr_le
  exact le_antisymm hle hge

/-- For a finite `p`-group `G`, `Nat.card (G ⧸ pMultiples p G) = p ^ groupRank G`. -/
theorem natCard_quotient_pMultiples_eq_pow_groupRank {p α : ℕ} (hp : p.Prime) {G : Type*}
    [AddCommGroup G] [Finite G] (hG : ∀ x : G, (p ^ α) • x = 0) :
    Nat.card (G ⧸ pMultiples p G) = p ^ groupRank G := by
  let φ : G →+ G := AddMonoidHom.mk' (fun x : G => p • x) (fun x y => nsmul_add x y p)
  have hcard1 : Nat.card G = Nat.card (G ⧸ φ.ker) * Nat.card φ.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  have hcard2 : Nat.card G = Nat.card (G ⧸ φ.range) * Nat.card φ.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have heq : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  have hq : Nat.card (G ⧸ φ.range) = Nat.card φ.ker := by
    rw [heq, mul_comm] at hcard1
    exact Nat.eq_of_mul_eq_mul_right hpos (hcard2.symm.trans hcard1)
  change Nat.card (G ⧸ φ.range) = p ^ groupRank G
  rw [hq]
  exact natCard_pTorsion_eq_pow_groupRank hp hG

/-- Subgroup monotonicity of `groupRank` for finite `p`-groups. -/
theorem groupRank_le_of_le_primePow {p α : ℕ} (hp : p.Prime) {G : Type*} [AddCommGroup G]
    [Finite G] (hG : ∀ x : G, (p ^ α) • x = 0) {K H : AddSubgroup G} (hKH : K ≤ H) :
    groupRank K ≤ groupRank H := by
  have hK : ∀ x : K, (p ^ α) • x = 0 := fun x => Subtype.ext (hG x.1)
  have hH : ∀ x : H, (p ^ α) • x = 0 := fun x => Subtype.ext (hG x.1)
  have hinj : Function.Injective (fun x : pTorsion p K =>
      (⟨⟨x.1.1, hKH x.1.2⟩, by
        change p • (⟨x.1.1, hKH x.1.2⟩ : H) = 0
        apply Subtype.ext
        simpa using congrArg Subtype.val (show p • x.1 = 0 from x.2)⟩ :
        pTorsion p H)) := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun z : pTorsion p H => z.1.1) hab))
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [natCard_pTorsion_eq_pow_groupRank hp hK, natCard_pTorsion_eq_pow_groupRank hp hH] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

/-- Quotient / surjective homomorphism monotonicity of `groupRank` for finite `p`-groups. -/
theorem groupRank_le_of_surjective_primePow {p α : ℕ} (hp : p.Prime) {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (hG : ∀ x : G, (p ^ α) • x = 0) (f : G →+ H) (hf : Function.Surjective f) :
    groupRank H ≤ groupRank G := by
  have hH : ∀ y : H, (p ^ α) • y = 0 := fun y => by
    obtain ⟨x, rfl⟩ := hf y
    rw [← map_nsmul, hG x, map_zero]
  let qf : G ⧸ pMultiples p G →+ H ⧸ pMultiples p H :=
    QuotientAddGroup.map (pMultiples p G) (pMultiples p H) f (by
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, by change p • f x = f (p • x); rw [map_nsmul]⟩)
  have hqsurj : Function.Surjective qf := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hcard := Nat.card_le_card_of_surjective qf hqsurj
  rw [natCard_quotient_pMultiples_eq_pow_groupRank hp hH,
      natCard_quotient_pMultiples_eq_pow_groupRank hp hG] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard

/-- Product additivity of `groupRank` for finite `p`-groups. -/
theorem groupRank_prod_primePow {p α : ℕ} (hp : p.Prime) {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] [Finite H]
    (hG : ∀ x : G, (p ^ α) • x = 0) (hH : ∀ y : H, (p ^ α) • y = 0) :
    groupRank (G × H) = groupRank G + groupRank H := by
  have hGH : ∀ z : G × H, (p ^ α) • z = 0 := fun ⟨x, y⟩ => Prod.ext (hG x) (hH y)
  let e : pTorsion p (G × H) ≃ pTorsion p G × pTorsion p H :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ =>
        (⟨x, congrArg Prod.fst (show p • (x, y) = 0 from h)⟩,
         ⟨y, congrArg Prod.snd (show p • (x, y) = 0 from h)⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), Prod.ext hx hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Nat.card (pTorsion p (G × H)) =
      Nat.card (pTorsion p G) * Nat.card (pTorsion p H) := by
    rw [Nat.card_congr e, Nat.card_prod]
  rw [natCard_pTorsion_eq_pow_groupRank hp hGH, natCard_pTorsion_eq_pow_groupRank hp hG,
      natCard_pTorsion_eq_pow_groupRank hp hH, ← pow_add] at hcard
  exact Nat.pow_right_injective hp.one_lt hcard

/-- `ZMod p`-module structure on `G ⧸ pMultiples p G` for any additive abelian group `G`. -/
@[instance_reducible]
private def zmodModuleQuotient {p : ℕ} [NeZero p] (G : Type*) [AddCommGroup G] :
    Module (ZMod p) (G ⧸ pMultiples p G) :=
  { smul := fun a x => a.val • x
    one_smul := fun x => by
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
      change ((1 : ZMod p).val) • (QuotientAddGroup.mk g : G ⧸ pMultiples p G) =
        QuotientAddGroup.mk g
      rcases eq_or_ne p 1 with rfl | hp1
      · have h0 : QuotientAddGroup.mk g = (0 : G ⧸ pMultiples 1 G) := by
          rw [QuotientAddGroup.eq_zero_iff]; exact ⟨g, by change 1 • g = g; simp⟩
        rw [h0, smul_zero]
      · have : Fact (1 < p) := ⟨by have := NeZero.ne p; omega⟩
        simp [ZMod.val_one]
    mul_smul := fun a b x => by
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
      change (a * b).val • (QuotientAddGroup.mk g : G ⧸ pMultiples p G) =
        a.val • (b.val • (QuotientAddGroup.mk g : G ⧸ pMultiples p G))
      rw [← mul_nsmul', ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul,
          QuotientAddGroup.eq]
      have hmod : (a * b).val % p = (a.val * b.val) % p := by rw [ZMod.val_mul, Nat.mod_mod]
      have hdvd : (p : ℤ) ∣ ((a.val * b.val : ℕ) : ℤ) - (((a * b).val : ℕ) : ℤ) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
        have : (((a.val * b.val : ℕ) : ℤ) % p) = ((((a * b).val : ℕ) : ℤ) % p) := by
          exact_mod_cast hmod.symm
        rw [this, sub_self, Int.zero_emod]
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k • g, ?_⟩
      change p • (k • g) = -((a * b).val • g) + (a.val * b.val) • g
      rw [← sub_eq_neg_add, ← natCast_zsmul g (a.val * b.val), ← natCast_zsmul g (a * b).val,
          sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg, hk, mul_zsmul, natCast_zsmul]
    smul_zero := fun a => nsmul_zero a.val
    smul_add := fun a x y => nsmul_add x y a.val
    add_smul := fun a b x => by
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
      change (a + b).val • (QuotientAddGroup.mk g : G ⧸ pMultiples p G) =
        a.val • (QuotientAddGroup.mk g : G ⧸ pMultiples p G) +
        b.val • (QuotientAddGroup.mk g : G ⧸ pMultiples p G)
      rw [← add_nsmul, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul,
          QuotientAddGroup.eq]
      have hmod : (a + b).val % p = (a.val + b.val) % p := by rw [ZMod.val_add, Nat.mod_mod]
      have hdvd : (p : ℤ) ∣ ((a.val + b.val : ℕ) : ℤ) - (((a + b).val : ℕ) : ℤ) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
        have : (((a.val + b.val : ℕ) : ℤ) % p) = ((((a + b).val : ℕ) : ℤ) % p) := by
          exact_mod_cast hmod.symm
        rw [this, sub_self, Int.zero_emod]
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k • g, ?_⟩
      change p • (k • g) = -((a + b).val • g) + (a.val + b.val) • g
      rw [← sub_eq_neg_add, ← natCast_zsmul g (a.val + b.val), ← natCast_zsmul g (a + b).val,
          sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg, hk, mul_zsmul, natCast_zsmul]
    zero_smul := fun x => by change (0 : ZMod p).val • x = 0; simp }

/-- Nakayama's lemma for finite `p`-groups: if `S ≤ G` surjects onto `G ⧸ pG`, then `S = ⊤`. -/
theorem eq_top_of_surj_quotient_pMultiples {p α : ℕ} {G : Type*} [AddCommGroup G]
    (hG : ∀ x : G, (p ^ α) • x = 0) {S : AddSubgroup G}
    (hsurj : ∀ g : G, ∃ s ∈ S, ∃ y : G, g = s + p • y) : S = ⊤ := by
  have hstep : ∀ k : ℕ, ∀ g : G, ∃ s ∈ S, ∃ y : G, g = s + (p ^ k) • y := by
    intro k
    induction k with
    | zero => intro g; exact ⟨0, S.zero_mem, g, by simp⟩
    | succ k ih =>
      intro g
      obtain ⟨s₁, hs₁, y₁, rfl⟩ := ih g
      obtain ⟨s₂, hs₂, y₂, rfl⟩ := hsurj y₁
      refine ⟨s₁ + (p ^ k) • s₂, S.add_mem hs₁ (S.nsmul_mem hs₂ _), y₂, ?_⟩
      rw [smul_add, add_assoc, ← mul_nsmul', ← pow_succ]
  rw [eq_top_iff]
  intro g _
  obtain ⟨s, hs, y, rfl⟩ := hstep α g
  simpa [hG y] using hs

/-! ### 2. Proposition A.2: Row space ≃+ Column space over `ZMod m` -/

private lemma zmod_rectDiagonal_snf {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    ∃ (r : ℕ) (_ : r ≤ k) (_ : r ≤ l) (U : GL (Fin k) (ZMod m)) (V : GL (Fin l) (ZMod m))
      (d : Fin r → ZMod m),
      (U : Matrix (Fin k) (Fin k) (ZMod m)) * A * (V : Matrix (Fin l) (Fin l) (ZMod m)) =
        Matrix.rectDiagonal k l d := by
  let Aint : Matrix (Fin k) (Fin l) ℤ := A.map (fun x => ZMod.valMinAbs x)
  have hAmap : Aint.map (Int.castRingHom (ZMod m)) = A := by
    ext i j
    simp [Aint]
  obtain ⟨r, hrk, hrl, U, V, d, _, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form Aint
  let f := Int.castRingHom (ZMod m)
  let Um : GL (Fin k) (ZMod m) := Matrix.GeneralLinearGroup.map f U
  let Vm : GL (Fin l) (ZMod m) := Matrix.GeneralLinearGroup.map f V
  refine ⟨r, hrk, hrl, Um, Vm, fun i => f (d i), ?_⟩
  have hU : (Um : Matrix (Fin k) (Fin k) (ZMod m)) = (U : Matrix (Fin k) (Fin k) ℤ).map f := by
    ext i j; exact Matrix.GeneralLinearGroup.map_apply f i j U
  have hV : (Vm : Matrix (Fin l) (Fin l) (ZMod m)) = (V : Matrix (Fin l) (Fin l) ℤ).map f := by
    ext i j; exact Matrix.GeneralLinearGroup.map_apply f i j V
  have hmap := congrArg (Matrix.map · f) hSNF
  rw [Matrix.map_mul, Matrix.map_mul, hAmap, ← hU, ← hV] at hmap
  refine hmap.trans ?_
  ext i j
  simp only [Matrix.map_apply, Matrix.rectDiagonal_def, Matrix.of_apply]
  split_ifs <;> simp

private lemma colSpace_mul_unit_right {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m))
    (V : GL (Fin l) (ZMod m)) :
    colSpace (A * (V : Matrix (Fin l) (Fin l) (ZMod m))) = colSpace A := by
  ext y
  simp only [mem_colSpace_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨V.1 *ᵥ x, Matrix.mulVec_mulVec x A V.1⟩
  · rintro ⟨x, rfl⟩
    refine ⟨V.inv *ᵥ x, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, V.val_inv, Matrix.mul_one]

private def colSpaceEquivUnitLeft {k l m : ℕ} (U : GL (Fin k) (ZMod m))
    (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    colSpace A ≃+ colSpace (U.1 * A) where
  toFun y := ⟨U.1 *ᵥ y.1, by
    rcases y.2 with ⟨x, hx⟩
    exact ⟨x, by simp [hx]⟩⟩
  invFun z := ⟨U.inv *ᵥ z.1, by
    rcases z.2 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change A *ᵥ x = U.inv *ᵥ z.1
    rw [← hx, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, U.inv_val,
      Matrix.one_mul]⟩
  left_inv y := by
    apply Subtype.ext
    change U.inv *ᵥ (U.1 *ᵥ y.1) = y.1
    rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec]
  right_inv z := by
    apply Subtype.ext
    change U.1 *ᵥ (U.inv *ᵥ z.1) = z.1
    rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
  map_add' y₁ y₂ := by
    apply Subtype.ext
    exact Matrix.mulVec_add U.1 y₁.1 y₂.1

private def colSpaceRectDiagonalEquiv {k l r m : ℕ} (hrk : r ≤ k) (hrl : r ≤ l)
    (d : Fin r → ZMod m) :
    colSpace (Matrix.rectDiagonal k l d) ≃+
      ∀ i : Fin r, AddSubgroup.zmultiples (d i) where
  toFun y := fun i => ⟨y.1 ⟨i.1, lt_of_lt_of_le i.2 hrk⟩, by
    rcases y.2 with ⟨x, hx⟩
    have hi := congrFun hx.symm ⟨i.1, lt_of_lt_of_le i.2 hrk⟩
    simp only [Matrix.mulVecLin_apply, Matrix.rectDiagonal_mulVec_apply] at hi
    have hlt : i.1 < r ∧ i.1 < l := ⟨i.2, lt_of_lt_of_le i.2 hrl⟩
    rw [dite_eq_left hlt] at hi
    rw [hi, mul_comm]
    have hval : (x ⟨i.1, hlt.2⟩) = ((ZMod.valMinAbs (x ⟨i.1, hlt.2⟩) : ℤ) : ZMod m) := by simp
    rw [hval]
    exact ⟨ZMod.valMinAbs (x ⟨i.1, hlt.2⟩), by simp [zsmul_eq_mul]⟩⟩
  invFun w := ⟨fun j => if h : j.1 < r then (w ⟨j.1, h⟩).1 else 0, by
    have hch : ∀ i : Fin r, ∃ c : ℤ, c • d i = (w i).1 := fun i => (w i).2
    choose c hc using hch
    refine ⟨fun j => if h : j.1 < r then (c ⟨j.1, h⟩ : ZMod m) else 0, ?_⟩
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.rectDiagonal_mulVec_apply]
    by_cases hj : j.1 < r
    · have hjl : j.1 < l := lt_of_lt_of_le hj hrl
      rw [dite_eq_left ⟨hj, hjl⟩, dite_eq_left hj, dite_eq_left hj, ← hc ⟨j.1, hj⟩,
        zsmul_eq_mul, mul_comm]
    · have hnot : ¬ (j.1 < r ∧ j.1 < l) := fun h => hj h.1
      rw [dite_eq_right hnot, dite_eq_right hj]⟩
  left_inv y := by
    ext j
    rcases y.2 with ⟨x, hx⟩
    dsimp only
    by_cases hj : j.1 < r
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]
      have hi := congrFun hx.symm j
      simp only [Matrix.mulVecLin_apply, Matrix.rectDiagonal_mulVec_apply] at hi
      have hnot : ¬ (j.1 < r ∧ j.1 < l) := fun h => hj h.1
      rw [dite_eq_right hnot] at hi
      exact hi.symm
  right_inv w := by
    ext i
    simp [i.isLt]
  map_add' y₁ y₂ := by
    ext i
    rfl

private def addSubgroupEquivOfEq {G : Type*} [AddCommGroup G] {S T : AddSubgroup G} (h : S = T) :
    S ≃+ T :=
  { toFun := fun x => ⟨x.1, h ▸ x.2⟩
    invFun := fun y => ⟨y.1, h.symm ▸ y.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }

/-- **Proposition A.2**: For any matrix `A` over `ZMod m`, the subgroup generated by the rows of
`A` is isomorphic to the subgroup generated by the columns of `A`. -/
theorem rowSpace_equiv_colSpace {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    Nonempty (rowSpace A ≃+ colSpace A) := by
  obtain ⟨r, hrk, hrl, U, V, d, hSNF⟩ := zmod_rectDiagonal_snf A
  let D := Matrix.rectDiagonal k l d
  have hcol1 : colSpace (A * V.1) = colSpace A := colSpace_mul_unit_right A V
  have hcol2 : U.1 * (A * V.1) = D := by
    rw [← Matrix.mul_assoc]; exact hSNF
  let eColA : colSpace A ≃+ colSpace D :=
    (addSubgroupEquivOfEq hcol1.symm).trans <|
      (colSpaceEquivUnitLeft U (A * V.1)).trans <|
        addSubgroupEquivOfEq (congrArg colSpace hcol2)
  let Ut : GL (Fin k) (ZMod m) :=
    { val := U.1ᵀ
      inv := U.invᵀ
      val_inv := by rw [← Matrix.transpose_mul, U.inv_val, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, U.val_inv, Matrix.transpose_one] }
  let Vt : GL (Fin l) (ZMod m) :=
    { val := V.1ᵀ
      inv := V.invᵀ
      val_inv := by rw [← Matrix.transpose_mul, V.inv_val, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, V.val_inv, Matrix.transpose_one] }
  have hSNFt : Vt.1 * (Aᵀ * Ut.1) = Matrix.rectDiagonal l k d := by
    calc
      Vt.1 * (Aᵀ * Ut.1) = V.1ᵀ * (Aᵀ * U.1ᵀ) := rfl
      _ = (U.1 * A * V.1)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul]
      _ = (Matrix.rectDiagonal k l d)ᵀ := by rw [hSNF]
      _ = Matrix.rectDiagonal l k d := Matrix.rectDiagonal_transpose k l d
  have hrow1 : colSpace (Aᵀ * Ut.1) = rowSpace A :=
    colSpace_mul_unit_right Aᵀ Ut
  let eRowA : rowSpace A ≃+ colSpace (Matrix.rectDiagonal l k d) :=
    (addSubgroupEquivOfEq hrow1.symm).trans <|
      (colSpaceEquivUnitLeft Vt (Aᵀ * Ut.1)).trans <|
        addSubgroupEquivOfEq (congrArg colSpace hSNFt)
  exact ⟨eRowA.trans <|
    (colSpaceRectDiagonalEquiv hrl hrk d).trans <|
      (colSpaceRectDiagonalEquiv hrk hrl d).symm.trans eColA.symm⟩

/-- **Proposition A.2 (rank corollary)**: Row rank equals column rank over every `ZMod m`. -/
theorem matrixRowRank_eq_matrixRank {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    matrixRowRank A = matrixRank A := by
  obtain ⟨e⟩ := rowSpace_equiv_colSpace A
  exact groupRank_congr e

theorem matrixRank_transpose {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    matrixRank Aᵀ = matrixRank A :=
  matrixRowRank_eq_matrixRank A

theorem matrixRank_mul_unit_right {k l m : ℕ} (A : Matrix (Fin k) (Fin l) (ZMod m))
    (V : GL (Fin l) (ZMod m)) :
    matrixRank (A * (V : Matrix (Fin l) (Fin l) (ZMod m))) = matrixRank A := by
  rw [matrixRank_eq_groupRank_colSpace, colSpace_mul_unit_right,
    ← matrixRank_eq_groupRank_colSpace]

theorem matrixRank_unit_mul_left {k l m : ℕ} (U : GL (Fin k) (ZMod m))
    (A : Matrix (Fin k) (Fin l) (ZMod m)) :
    matrixRank ((U : Matrix (Fin k) (Fin k) (ZMod m)) * A) = matrixRank A :=
  (groupRank_congr (colSpaceEquivUnitLeft U A)).symm

/-! ### 3. Prime-power matrix rank properties & Proposition A.3 (`pr:fullrank`) -/

private lemma primePow_nsmul_zero {p α k : ℕ} (x : Fin k → ZMod (p ^ α)) :
    (p ^ α) • x = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma primePow_addSubgroup_nsmul_zero {p α k : ℕ} (S : AddSubgroup (Fin k → ZMod (p ^ α)))
    (x : S) : (p ^ α) • x = 0 :=
  Subtype.ext (primePow_nsmul_zero x.1)

/-- `matrixRank A ≤ l` over `ZMod (p ^ α)`. -/
theorem matrixRank_le_cols {p α k l : ℕ} (hp : p.Prime)
    (A : Matrix (Fin k) (Fin l) (ZMod (p ^ α))) :
    matrixRank A ≤ l := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  let f : (Fin l → ZMod (p ^ α)) →+ colSpace A :=
    { toFun := fun x => ⟨A *ᵥ x, ⟨x, rfl⟩⟩
      map_zero' := Subtype.ext (Matrix.mulVec_zero A)
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add A x y) }
  have hsurj : Function.Surjective f := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have hle := groupRank_le_of_surjective_primePow hp primePow_nsmul_zero f hsurj
  exact hle.trans (groupRank_le_of_hasCyclicDecomp ⟨fun _ => p ^ α, ⟨AddEquiv.refl _⟩⟩)

theorem matrixRank_le_rows {p α k l : ℕ} (hp : p.Prime)
    (A : Matrix (Fin k) (Fin l) (ZMod (p ^ α))) :
    matrixRank A ≤ k := by
  rw [← matrixRank_transpose]
  exact matrixRank_le_cols hp Aᵀ

/-- Subadditivity of `matrixRank` over `ZMod (p ^ α)`. -/
theorem matrixRank_add_le {p α k l : ℕ} (hp : p.Prime)
    (A B : Matrix (Fin k) (Fin l) (ZMod (p ^ α))) :
    matrixRank (A + B) ≤ matrixRank A + matrixRank B := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  let S : AddSubgroup (Fin k → ZMod (p ^ α)) := colSpace A ⊔ colSpace B
  have hAB : colSpace (A + B) ≤ S := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact AddSubgroup.add_mem S
      (AddSubgroup.mem_sup_left ⟨x, rfl⟩) (AddSubgroup.mem_sup_right ⟨x, rfl⟩)
  have h1 : groupRank (colSpace (A + B)) ≤ groupRank S :=
    groupRank_le_of_le_primePow hp primePow_nsmul_zero hAB
  let addHom : colSpace A × colSpace B →+ S :=
    { toFun := fun ⟨u, v⟩ => ⟨u.1 + v.1, AddSubgroup.add_mem S
        (AddSubgroup.mem_sup_left u.2) (AddSubgroup.mem_sup_right v.2)⟩
      map_zero' := Subtype.ext (add_zero 0)
      map_add' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ => Subtype.ext (add_add_add_comm u₁.1 u₂.1 v₁.1 v₂.1) }
  have hsurj : Function.Surjective addHom := by
    rintro ⟨z, hz⟩
    rw [AddSubgroup.mem_sup] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have h2 : groupRank S ≤ groupRank (colSpace A × colSpace B) :=
    groupRank_le_of_surjective_primePow hp
      (fun ⟨u, v⟩ => Prod.ext (primePow_addSubgroup_nsmul_zero _ u)
        (primePow_addSubgroup_nsmul_zero _ v))
      addHom hsurj
  have h3 := groupRank_prod_primePow hp (primePow_addSubgroup_nsmul_zero (colSpace A))
    (primePow_addSubgroup_nsmul_zero (colSpace B))
  exact h1.trans (h2.trans h3.le)

/-- Submatrix rank is at most matrix rank over `ZMod (p ^ α)`. -/
theorem matrixRank_submatrix_le {p α k l k' l' : ℕ} (hp : p.Prime)
    (A : Matrix (Fin k) (Fin l) (ZMod (p ^ α)))
    (f : Fin k' → Fin k) (g : Fin l' → Fin l) :
    matrixRank (A.submatrix f g) ≤ matrixRank A := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hcol : matrixRank (A.submatrix id g) ≤ matrixRank A := by
    refine groupRank_le_of_le_primePow hp primePow_nsmul_zero ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨fun j => ∑ i : Fin l', if g i = j then x i else 0, ?_⟩
    funext r
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  let proj : colSpace (A.submatrix id g) →+ colSpace (A.submatrix f g) :=
    { toFun := fun y => ⟨y.1 ∘ f, by
        rcases y.2 with ⟨x, hx⟩
        exact ⟨x, by
          funext i
          have hi := congrFun hx (f i)
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hi⟩⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hsurj : Function.Surjective proj := by
    rintro ⟨y, x, hx⟩
    refine ⟨⟨(A.submatrix id g) *ᵥ x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    funext i
    change ((A.submatrix id g) *ᵥ x) (f i) = y i
    have hi := congrFun hx i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hi
  have hrow : matrixRank (A.submatrix f g) ≤ matrixRank (A.submatrix id g) :=
    groupRank_le_of_surjective_primePow hp (primePow_addSubgroup_nsmul_zero _) proj hsurj
  exact hrow.trans hcol

/-- `matrixRank` is monotone under reduction `ZMod (p ^ β) → ZMod (p ^ α)` for `α ≤ β`. -/
theorem matrixRank_map_castHom_le {p α β k l : ℕ} (hp : p.Prime) (hαβ : α ≤ β)
    (A : Matrix (Fin k) (Fin l) (ZMod (p ^ β))) :
    matrixRank (A.map (ZMod.castHom (Nat.pow_dvd_pow p hαβ) (ZMod (p ^ α)))) ≤
      matrixRank A := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : NeZero (p ^ β) := ⟨pow_ne_zero β hp.ne_zero⟩
  let φ := ZMod.castHom (Nat.pow_dvd_pow p hαβ) (ZMod (p ^ α))
  have hφsurj : Function.Surjective φ := ZMod.castHom_surjective (Nat.pow_dvd_pow p hαβ)
  let red : colSpace A →+ colSpace (A.map φ) :=
    { toFun := fun y => ⟨fun i => φ (y.1 i), by
        rcases y.2 with ⟨x, hx⟩
        exact ⟨fun j => φ (x j), by
          funext i
          have hi := congrFun hx i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
          rw [← hi, map_sum]
          refine Finset.sum_congr rfl fun j _ => (map_mul φ _ _).symm⟩⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero φ)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add φ _ _) }
  have hsurj : Function.Surjective red := by
    rintro ⟨y, x, hx⟩
    choose x' hx' using fun j => hφsurj (x j)
    refine ⟨⟨A.mulVecLin x', ⟨x', rfl⟩⟩, Subtype.ext ?_⟩
    funext i
    change φ ((A *ᵥ x') i) = y i
    have hi := congrFun hx i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    rw [← hi, map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul, hx']
  exact groupRank_le_of_surjective_primePow hp (primePow_addSubgroup_nsmul_zero _) red hsurj

/-- Diagonal rigidity is monotone under reduction `ZMod (p ^ β) → ZMod (p ^ α)` for `α ≤ β`. -/
theorem diagRigidity_map_castHom_le {p α β n : ℕ} (hp : p.Prime) (hαβ : α ≤ β)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ β))) :
    diagRigidity (A.map (ZMod.castHom (Nat.pow_dvd_pow p hαβ) (ZMod (p ^ α)))) ≤
      diagRigidity A := by
  let φ := ZMod.castHom (Nat.pow_dvd_pow p hαβ) (ZMod (p ^ α))
  obtain ⟨D, hD⟩ := exists_diagonal_matrixRank_eq_diagRigidity A
  have hmap : (A + Matrix.diagonal D).map φ = A.map φ + Matrix.diagonal (φ ∘ D) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  have hle : diagRigidity (A.map φ) ≤ matrixRank (A.map φ + Matrix.diagonal (φ ∘ D)) :=
    isDiagonalRigid_diagRigidity (A.map φ) (φ ∘ D)
  rw [← hmap] at hle
  exact hle.trans ((matrixRank_map_castHom_le hp hαβ _).trans hD.le)

/-- **Proposition A.3 (`pr:fullrank`, Part 1)**: Over a prime power `ZMod (p ^ α)`, a matrix `A`
of rank `r` has `r` rows whose span equals `rowSpace A`. -/
theorem exists_spanning_rows_of_primePow {p α k l : ℕ} (hp : p.Prime)
    (A : Matrix (Fin k) (Fin l) (ZMod (p ^ α))) :
    ∃ e : Fin (matrixRank A) ↪ Fin k,
      rowSpace (A.submatrix e id) = rowSpace A := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  let R := rowSpace A
  let V := R ⧸ pMultiples p R
  let _ : Module (ZMod p) V := zmodModuleQuotient R
  have hcardV : Nat.card V = p ^ matrixRank A := by
    rw [← matrixRowRank_eq_matrixRank]
    exact natCard_quotient_pMultiples_eq_pow_groupRank hp (primePow_addSubgroup_nsmul_zero R)
  have hfinrank : Module.finrank (ZMod p) V = matrixRank A := by
    have := Fintype.ofFinite V
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
    rw [← Nat.card_eq_fintype_card, ZMod.card, hcardV] at hcard
    exact (Nat.pow_right_injective hp.one_lt hcard).symm
  let rowInR : Fin k → R := fun i => ⟨A i, ⟨Pi.single i 1, by
    funext j
    simp⟩⟩
  let rowInV : Fin k → V := fun i => QuotientAddGroup.mk (rowInR i)
  have hspanV : Submodule.span (ZMod p) (Set.range rowInV) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨⟨y, x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective v
    have hy : (⟨y, x, hx⟩ : R) = ∑ i : Fin k, (x i).val • rowInR i := by
      ext j
      have hj := congrFun hx.symm j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      change y j = (AddSubgroup.subtype R (∑ i : Fin k, (x i).val • rowInR i)) j
      rw [hj, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change A i j * x i = ((x i).val • (rowInR i).1) j
      simp [rowInR, nsmul_eq_mul, mul_comm]
    have hq : QuotientAddGroup.mk (⟨y, x, hx⟩ : R) =
        ∑ i : Fin k, ((x i).val : ZMod p) • rowInV i := by
      change QuotientAddGroup.mk' (pMultiples p R) (⟨y, x, hx⟩ : R) = _
      rw [hy, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [QuotientAddGroup.mk'_apply]
      change (QuotientAddGroup.mk ((x i).val • rowInR i) : V) =
        (((x i).val : ZMod p).val) • (QuotientAddGroup.mk (rowInR i) : V)
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
      rw [ZMod.val_natCast]
      refine ⟨-(((x i).val / p) • rowInR i), ?_⟩
      change p • (-(((x i).val / p) • rowInR i)) =
        -((x i).val • rowInR i) + ((x i).val % p) • rowInR i
      have hadd : (x i).val = p * ((x i).val / p) + (x i).val % p :=
        (Nat.div_add_mod (x i).val p).symm
      conv_rhs => lhs; rw [hadd, add_nsmul, mul_nsmul']
      rw [smul_neg]
      abel
    rw [hq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent (ZMod p) (Set.range rowInV)
  have htop : Submodule.span (ZMod p) (Set.range ((↑) : s → V)) = ⊤ := by
    simpa [Subtype.range_coe] using hs_span.trans hspanV
  let b : Module.Basis s (ZMod p) V := Module.Basis.mk hs_ind htop.ge
  have : Fintype s := Set.Finite.fintype (Set.toFinite s)
  have hcards : Fintype.card s = matrixRank A := by
    rw [← Module.finrank_eq_card_basis b, hfinrank]
  have hpre : ∀ u : s, ∃ i : Fin k, rowInV i = u.1 := fun u => hs_sub u.2
  choose idx hidx using hpre
  have hidx_inj : Function.Injective idx := fun u₁ u₂ h => by
    apply Subtype.ext
    rw [← hidx u₁, ← hidx u₂, h]
  let eFin : Fin (matrixRank A) ≃ s := (Fintype.equivFinOfCardEq hcards).symm
  let e : Fin (matrixRank A) ↪ Fin k := ⟨idx ∘ eFin, hidx_inj.comp eFin.injective⟩
  refine ⟨e, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨fun i => ∑ t : Fin (matrixRank A), if e t = i then x t else 0, ?_⟩
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  · let S : AddSubgroup R :=
      { carrier := {r | r.1 ∈ rowSpace (A.submatrix e id)}
        add_mem' := fun ha hb => AddSubgroup.add_mem (rowSpace (A.submatrix e id)) ha hb
        zero_mem' := AddSubgroup.zero_mem (rowSpace (A.submatrix e id))
        neg_mem' := fun ha => AddSubgroup.neg_mem (rowSpace (A.submatrix e id)) ha }
    have hSe : ∀ t : Fin (matrixRank A), rowInR (e t) ∈ S := fun t => by
      refine ⟨Pi.single t 1, ?_⟩
      funext j
      simp [rowInR, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    have hS_top : S = ⊤ := by
      refine eq_top_of_surj_quotient_pMultiples (primePow_addSubgroup_nsmul_zero R) fun g => ?_
      have hrep := b.sum_repr (QuotientAddGroup.mk g)
      let c : Fin (matrixRank A) → ℕ := fun t => (b.repr (QuotientAddGroup.mk g) (eFin t)).val
      let s0 : R := ∑ t : Fin (matrixRank A), c t • rowInR (e t)
      have hs0 : s0 ∈ S := AddSubgroup.sum_mem S fun t _ => S.nsmul_mem (hSe t) _
      have hqeq : (QuotientAddGroup.mk s0 : V) = QuotientAddGroup.mk g := by
        rw [← hrep]
        calc
          (QuotientAddGroup.mk s0 : V)
              = ∑ t : Fin (matrixRank A), (c t) • rowInV (e t) := by
                change QuotientAddGroup.mk' (pMultiples p R) s0 = _
                simp only [s0, map_sum, map_nsmul]
                rfl
          _ = ∑ t : Fin (matrixRank A),
                (b.repr (QuotientAddGroup.mk g) (eFin t)) • (eFin t : V) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                have hrow : rowInV (e t) = (eFin t).1 := hidx (eFin t)
                rw [hrow]
                rfl
          _ = ∑ u : s, (b.repr (QuotientAddGroup.mk g) u) • (u : V) :=
                Equiv.sum_comp eFin (fun u : s => (b.repr (QuotientAddGroup.mk g) u) • (u : V))
          _ = ∑ u : s, (b.repr (QuotientAddGroup.mk g) u) • b u :=
                Finset.sum_congr rfl fun u _ => by simp [b]
      have hdiff : -s0 + g ∈ pMultiples p R := QuotientAddGroup.eq.mp hqeq
      obtain ⟨y, hy⟩ := hdiff
      refine ⟨s0, hs0, y, ?_⟩
      change p • y = -s0 + g at hy
      rw [hy]
      abel
    intro y hy
    have hmem : (⟨y, hy⟩ : R) ∈ S := by rw [hS_top]; trivial
    exact hmem

/-- **Proposition A.3 (`pr:fullrank`, Part 2)**: Over `ZMod (p ^ α)`, a matrix `A` of rank `r`
contains an `r × r` submatrix of rank `r`. -/
theorem exists_fullRank_submatrix_of_primePow {p α k l : ℕ} (hp : p.Prime)
    (A : Matrix (Fin k) (Fin l) (ZMod (p ^ α))) :
    ∃ (eI : Fin (matrixRank A) ↪ Fin k) (eJ : Fin (matrixRank A) ↪ Fin l),
      matrixRank (A.submatrix eI eJ) = matrixRank A := by
  obtain ⟨eI, hrow⟩ := exists_spanning_rows_of_primePow hp A
  have hr1 : matrixRank (A.submatrix eI id) = matrixRank A := by
    rw [← matrixRowRank_eq_matrixRank (A.submatrix eI id),
      matrixRowRank_eq_groupRank_rowSpace, hrow]
    exact matrixRowRank_eq_matrixRank A
  obtain ⟨eJ', hcol⟩ := exists_spanning_rows_of_primePow hp (A.submatrix eI id)ᵀ
  have hrt : matrixRank (A.submatrix eI id)ᵀ = matrixRank A := by
    rw [matrixRank_transpose, hr1]
  let eJ : Fin (matrixRank A) ↪ Fin l := (Fin.castOrderIso hrt.symm).toEmbedding.trans eJ'
  refine ⟨eI, eJ, ?_⟩
  have hsub : ((A.submatrix eI id)ᵀ.submatrix eJ' id) =
      (A.submatrix eI eJ)ᵀ.submatrix (Fin.castOrderIso hrt) id := by
    ext i j
    simp [eJ]
  have h1 : matrixRank ((A.submatrix eI id)ᵀ.submatrix eJ' id) = matrixRank A := by
    rw [← matrixRowRank_eq_matrixRank, matrixRowRank_eq_groupRank_rowSpace, hcol]
    exact (matrixRowRank_eq_matrixRank (A.submatrix eI id)ᵀ).trans hrt
  have hle1 : matrixRank (A.submatrix eI eJ) ≤ matrixRank A :=
    matrixRank_submatrix_le hp A eI eJ
  have hle2 : matrixRank A ≤ matrixRank (A.submatrix eI eJ) := by
    calc
      matrixRank A = matrixRank ((A.submatrix eI id)ᵀ.submatrix eJ' id) := h1.symm
      _ = matrixRank ((A.submatrix eI eJ)ᵀ.submatrix (Fin.castOrderIso hrt) id) := by rw [hsub]
      _ ≤ matrixRank (A.submatrix eI eJ)ᵀ := matrixRank_submatrix_le hp _ _ _
      _ = matrixRank (A.submatrix eI eJ) := matrixRank_transpose _
  exact le_antisymm hle1 hle2

/-- Any `t` distinct rows of an `r × r` matrix of full rank `r` over `ZMod (p ^ α)`
have rank `t`. -/
theorem matrixRank_submatrix_rows_of_fullRank {p α r t : ℕ} (hp : p.Prime)
    {A : Matrix (Fin r) (Fin r) (ZMod (p ^ α))} (hA : matrixRank A = r)
    (e : Fin t ↪ Fin r) :
    matrixRank (A.submatrix e id) = t := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  refine le_antisymm (matrixRank_le_rows hp _) ?_
  let R := rowSpace A
  let V := R ⧸ pMultiples p R
  let _ : Module (ZMod p) V := zmodModuleQuotient R
  have hcardV : Nat.card V = p ^ r := by
    rw [← hA, ← matrixRowRank_eq_matrixRank A]
    exact natCard_quotient_pMultiples_eq_pow_groupRank hp (primePow_addSubgroup_nsmul_zero R)
  have hfinrank : Module.finrank (ZMod p) V = r := by
    have := Fintype.ofFinite V
    have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
    rw [← Nat.card_eq_fintype_card, ZMod.card, hcardV] at hcard
    exact (Nat.pow_right_injective hp.one_lt hcard).symm
  let rowInR : Fin r → R := fun i => ⟨A i, ⟨Pi.single i 1, by
    funext j; simp⟩⟩
  let rowInV : Fin r → V := fun i => QuotientAddGroup.mk (rowInR i)
  have hspanV : Submodule.span (ZMod p) (Set.range rowInV) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨⟨y, x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective v
    have hy : (⟨y, x, hx⟩ : R) = ∑ i : Fin r, (x i).val • rowInR i := by
      ext j
      have hj := congrFun hx.symm j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      change y j = (AddSubgroup.subtype R (∑ i : Fin r, (x i).val • rowInR i)) j
      rw [hj, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change A i j * x i = ((x i).val • (rowInR i).1) j
      simp [rowInR, nsmul_eq_mul, mul_comm]
    have hq : QuotientAddGroup.mk (⟨y, x, hx⟩ : R) =
        ∑ i : Fin r, ((x i).val : ZMod p) • rowInV i := by
      change QuotientAddGroup.mk' (pMultiples p R) (⟨y, x, hx⟩ : R) = _
      rw [hy, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [QuotientAddGroup.mk'_apply]
      change (QuotientAddGroup.mk ((x i).val • rowInR i) : V) =
        (((x i).val : ZMod p).val) • (QuotientAddGroup.mk (rowInR i) : V)
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
      rw [ZMod.val_natCast]
      refine ⟨-(((x i).val / p) • rowInR i), ?_⟩
      change p • (-(((x i).val / p) • rowInR i)) =
        -((x i).val • rowInR i) + ((x i).val % p) • rowInR i
      have hadd : (x i).val = p * ((x i).val / p) + (x i).val % p :=
        (Nat.div_add_mod (x i).val p).symm
      conv_rhs => lhs; rw [hadd, add_nsmul, mul_nsmul']
      rw [smul_neg]
      abel
    rw [hq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hind : LinearIndependent (ZMod p) rowInV :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanV.ge
      (by rw [Fintype.card_fin, hfinrank])
  have hinde : LinearIndependent (ZMod p) (rowInV ∘ e) := hind.comp e e.injective
  let W : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range (rowInV ∘ e))
  have hdimW : Module.finrank (ZMod p) W = t := by
    rw [finrank_span_eq_card hinde, Fintype.card_fin]
  have hcardW : Nat.card W = p ^ t := by
    have := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := W),
      ZMod.card, hdimW]
  let R' := rowSpace (A.submatrix e id)
  have hR'le : R' ≤ R := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun i => ∑ s : Fin t, if e s = i then x s else 0, ?_⟩
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by simp
  let incl : R' →+ R := AddSubgroup.inclusion hR'le
  let qmap : R' ⧸ pMultiples p R' →+ V :=
    QuotientAddGroup.map (pMultiples p R') (pMultiples p R) incl (by
      rintro _ ⟨x, rfl⟩; exact ⟨incl x, by change p • incl x = incl (p • x); rw [map_nsmul]⟩)
  have hsurjW : ∀ w : W, ∃ z : R' ⧸ pMultiples p R', qmap z = w.1 := by
    rintro ⟨v, hv⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    let x : Fin t → ZMod (p ^ α) := fun s => ((c s).val : ZMod (p ^ α))
    let r' : R' := ⟨(A.submatrix e id)ᵀ *ᵥ x, ⟨x, rfl⟩⟩
    refine ⟨QuotientAddGroup.mk r', ?_⟩
    change QuotientAddGroup.mk' (pMultiples p R) (incl r') = ∑ s : Fin t, c s • rowInV (e s)
    have hr'eq : incl r' = ∑ s : Fin t, (c s).val • rowInR (e s) := by
      ext j
      change ((A.submatrix e id)ᵀ *ᵥ x) j =
        (AddSubgroup.subtype R (∑ s : Fin t, (c s).val • rowInR (e s))) j
      rw [map_sum, Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, x]
      refine Finset.sum_congr rfl fun s _ => ?_
      change A (e s) j * ((c s).val : ZMod (p ^ α)) = ((c s).val • (rowInR (e s)).1) j
      simp [rowInR, nsmul_eq_mul, mul_comm]
    rw [hr'eq, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change QuotientAddGroup.mk ((c s).val • rowInR (e s)) = c s • rowInV (e s)
    rw [QuotientAddGroup.mk_nsmul]
    rfl
  have hcard_le : Nat.card W ≤ Nat.card (R' ⧸ pMultiples p R') := by
    choose g hg using hsurjW
    have hginj : Function.Injective g := fun w₁ w₂ h => by
      apply Subtype.ext
      rw [← hg w₁, ← hg w₂, h]
    exact Nat.card_le_card_of_injective g hginj
  rw [hcardW, natCard_quotient_pMultiples_eq_pow_groupRank hp (primePow_addSubgroup_nsmul_zero R')]
    at hcard_le
  rw [← matrixRowRank_eq_matrixRank]
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le

/-- **Symmetric factorization**: If `A` is a symmetric `n × n` matrix over `ZMod (p ^ α)` of rank
`r`, there exist `e : Fin r ↪ Fin n` and `P : Matrix (Fin n) (Fin r) (ZMod (p ^ α))` such that
`A = P * (A.submatrix e e) * Pᵀ`. -/
theorem symm_eq_mul_submatrix_mul_transpose {p α n : ℕ} (hp : p.Prime)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ α))} (hsymm : A.IsSymm) :
    ∃ (e : Fin (matrixRank A) ↪ Fin n) (P : Matrix (Fin n) (Fin (matrixRank A)) (ZMod (p ^ α))),
      A = P * (A.submatrix e e) * Pᵀ := by
  obtain ⟨e, hrow⟩ := exists_spanning_rows_of_primePow hp A
  have hmem : ∀ i : Fin n, ∃ pvec : Fin (matrixRank A) → ZMod (p ^ α),
      (A.submatrix e id)ᵀ *ᵥ pvec = A i := by
    intro i
    have hi : A i ∈ rowSpace A := ⟨Pi.single i 1, by
      funext j; simp⟩
    rw [← hrow] at hi
    exact hi
  choose P hP using hmem
  let Pmat : Matrix (Fin n) (Fin (matrixRank A)) (ZMod (p ^ α)) := Matrix.of P
  have hPA : Pmat * A.submatrix e id = A := by
    ext i j
    have hij := congrFun (hP i) j
    simpa [Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hij
  refine ⟨e, Pmat, ?_⟩
  have h1 : A = (A.submatrix id e) * Pmatᵀ := by
    calc
      A = Aᵀ := hsymm.symm
      _ = (Pmat * A.submatrix e id)ᵀ := by rw [hPA]
      _ = (A.submatrix e id)ᵀ * Pmatᵀ := Matrix.transpose_mul _ _
      _ = (A.submatrix id e) * Pmatᵀ := by
        congr 1; ext i j; simp [Matrix.IsSymm.apply hsymm]
  have h2 : A.submatrix id e = Pmat * A.submatrix e e := by
    ext i j
    have := congrFun (congrFun hPA i) (e j)
    simpa [Matrix.mul_apply] using this.symm
  exact h1.trans (by rw [h2])

/-! ### 4. Kernel duality over `ZMod m` and Proposition A.4 (`pr:rr`) -/

/-- Over any `ZMod m` (`m ≥ 1`), if a vector `w` annihilates `ker V`, then `w ∈ rowSpace V`. -/
theorem mem_rowSpace_of_ker_subset {r n m : ℕ} (hm : 1 ≤ m)
    (V : Matrix (Fin r) (Fin n) (ZMod m)) (w : Fin n → ZMod m)
    (hker : ∀ u : Fin n → ZMod m, V *ᵥ u = 0 → w ⬝ᵥ u = 0) :
    w ∈ rowSpace V := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨k, hkr, hkn, U, W, d, hSNF⟩ := zmod_rectDiagonal_snf V
  let D := Matrix.rectDiagonal r n d
  let w' : Fin n → ZMod m := W.1ᵀ *ᵥ w
  have hker' : ∀ u' : Fin n → ZMod m, D *ᵥ u' = 0 → w' ⬝ᵥ u' = 0 := by
    intro u' hu'
    have hV : V *ᵥ (W.1 *ᵥ u') = 0 := by
      have hU : U.1 *ᵥ (V *ᵥ (W.1 *ᵥ u')) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSNF, hu']
      have hinv := congrArg (fun z => U.inv *ᵥ z) hU
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero, U.inv_val, Matrix.one_mulVec] at hinv
      exact hinv
    have h0 := hker (W.1 *ᵥ u') hV
    rw [Matrix.dotProduct_mulVec] at h0
    simpa [w', Matrix.mulVec_transpose] using h0
  have hw' : w' ∈ rowSpace D := by
    have hcoord : ∀ j : Fin n,
        ∃ c : ZMod m, (if h : j.1 < k then d ⟨j.1, h⟩ * c else 0) = w' j := by
      intro j
      by_cases hj : j.1 < k
      · let dj := d ⟨j.1, hj⟩
        let g := Nat.gcd dj.val m
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
        let q := m / g
        let u' : Fin n → ZMod m := Pi.single j (q : ZMod m)
        have hDu : D *ᵥ u' = 0 := by
          funext i
          simp only [D, Matrix.rectDiagonal_mulVec_apply, Pi.zero_apply]
          split_ifs with hi
          · by_cases hij : (⟨i.1, hi.2⟩ : Fin n) = j
            · have hi_eq : (⟨i.1, hi.1⟩ : Fin k) = ⟨j.1, hj⟩ :=
                Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)
              rw [hij, hi_eq]
              simp only [u', Pi.single_eq_same]
              have hmul : dj * (q : ZMod m) = ((dj.val * q : ℕ) : ZMod m) := by simp [dj]
              rw [hmul, ZMod.natCast_eq_zero_iff]
              have hgd : g ∣ dj.val := Nat.gcd_dvd_left _ _
              rcases hgd with ⟨a, ha⟩
              have hqm : m = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right dj.val m)).symm
              rw [ha, hqm]; exact ⟨a, by ring⟩
            · simp [u', Pi.single_eq_of_ne hij]
          · rfl
        have hwu : w' ⬝ᵥ u' = 0 := hker' u' hDu
        have hwj : w' j * (q : ZMod m) = 0 := by
          simpa [u', dotProduct, Pi.single_apply, mul_ite, mul_zero] using hwu
        have hdvd_m : m ∣ (w' j).val * q := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
          exact hwj
        have hqm : m = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right dj.val m)).symm
        have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hgpos
        have hgw : g ∣ (w' j).val := by
          have hdvd' : g * q ∣ (w' j).val * q := hqm ▸ hdvd_m
          exact (Nat.mul_dvd_mul_iff_right hqpos).mp hdvd'
        rcases hgw with ⟨t, ht⟩
        have hbez : (g : ℤ) = (dj.val : ℤ) * Nat.gcdA dj.val m + (m : ℤ) * Nat.gcdB dj.val m :=
          Nat.gcd_eq_gcd_ab dj.val m
        have hbezM : (g : ZMod m) = dj * ((Nat.gcdA dj.val m : ℤ) : ZMod m) := by
          have := congrArg (Int.cast : ℤ → ZMod m) hbez
          simpa [dj] using this
        refine ⟨((Nat.gcdA dj.val m : ℤ) : ZMod m) * (t : ZMod m), ?_⟩
        rw [dite_eq_left hj, ← mul_assoc, ← hbezM, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
      · refine ⟨0, ?_⟩
        rw [dite_eq_right hj]
        let u' : Fin n → ZMod m := Pi.single j 1
        have hDu : D *ᵥ u' = 0 := by
          funext i
          simp only [D, Matrix.rectDiagonal_mulVec_apply, Pi.zero_apply]
          split_ifs with hi
          · have hij : (⟨i.1, hi.2⟩ : Fin n) ≠ j := fun h => hj (congrArg Fin.val h ▸ hi.1)
            simp [u', Pi.single_eq_of_ne hij]
          · rfl
        have h0 := hker' u' hDu
        simpa [u', dotProduct, Pi.single_apply, mul_ite, mul_zero] using h0.symm
    choose c hc using hcoord
    refine ⟨fun i => if h : i.1 < k then c ⟨i.1, lt_of_lt_of_le h hkn⟩ else 0, ?_⟩
    funext j
    simp only [Matrix.mulVecLin_apply, D, Matrix.rectDiagonal_transpose,
      Matrix.rectDiagonal_mulVec_apply]
    by_cases hj : j.1 < k
    · have hjr : j.1 < r := lt_of_lt_of_le hj hkr
      rw [dite_eq_left ⟨hj, hjr⟩, dite_eq_left hj]
      simpa [hj] using hc j
    · have hnot : ¬ (j.1 < k ∧ j.1 < r) := fun h => hj h.1
      rw [dite_eq_right hnot]
      simpa [hj] using hc j
  rcases hw' with ⟨y, hy⟩
  refine ⟨U.1ᵀ *ᵥ y, ?_⟩
  have hDt : Dᵀ = W.1ᵀ * (Vᵀ * U.1ᵀ) := by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
      hSNF]
  have h1 : W.1ᵀ *ᵥ (Vᵀ *ᵥ (U.1ᵀ *ᵥ y)) = W.1ᵀ *ᵥ w := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hDt]
    exact hy
  have hWinv : W.invᵀ * W.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, W.val_inv, Matrix.transpose_one]
  have h2 : Vᵀ *ᵥ (U.1ᵀ *ᵥ y) = w := by
    calc
      Vᵀ *ᵥ (U.1ᵀ *ᵥ y) = (W.invᵀ * W.1ᵀ) *ᵥ (Vᵀ *ᵥ (U.1ᵀ *ᵥ y)) := by
        rw [hWinv, Matrix.one_mulVec]
      _ = W.invᵀ *ᵥ (W.1ᵀ *ᵥ (Vᵀ *ᵥ (U.1ᵀ *ᵥ y))) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = W.invᵀ *ᵥ (W.1ᵀ *ᵥ w) := by rw [h1]
      _ = (W.invᵀ * W.1ᵀ) *ᵥ w := Matrix.mulVec_mulVec _ _ _
      _ = w := by rw [hWinv, Matrix.one_mulVec]
  exact h2

/-- **Proposition A.4 (upper bound, all prime powers)**: `polyRank (quadForm A) ≤ matrixRank A`
for every symmetric matrix `A` over `ZMod (p ^ α)`. -/
theorem polyRank_quadForm_le_matrixRank {p α n : ℕ} (hp : p.Prime)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ α))} (hsymm : A.IsSymm) :
    polyRank (quadForm A) ≤ matrixRank A := by
  obtain ⟨e, P, hP⟩ := symm_eq_mul_submatrix_mul_transpose hp hsymm
  refine polyRank_le_of_factors ⟨Pᵀ, fun y => y ⬝ᵥ (A.submatrix e e *ᵥ y), fun x => ?_⟩
  have hlin : (fun i => Pᵀ i ⬝ᵥ x) = Pᵀ *ᵥ x := rfl
  rw [hlin, quadForm_apply]
  calc
    x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((P * A.submatrix e e * Pᵀ) *ᵥ x) := by rw [← hP]
    _ = x ⬝ᵥ (P *ᵥ (A.submatrix e e *ᵥ (Pᵀ *ᵥ x))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (x ᵥ* P) ⬝ᵥ (A.submatrix e e *ᵥ (Pᵀ *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
    _ = (Pᵀ *ᵥ x) ⬝ᵥ (A.submatrix e e *ᵥ (Pᵀ *ᵥ x)) := by rw [Matrix.mulVec_transpose]

/-- **Proposition A.4 (lower bound, all prime powers)**:
`matrixRank (2 • A) ≤ polyRank (quadForm A)` for every symmetric matrix `A` over `ZMod (p ^ α)`. -/
theorem matrixRank_two_smul_le_polyRank_quadForm {p α n : ℕ} (hp : p.Prime)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ α))} (hsymm : A.IsSymm) :
    matrixRank ((2 : ZMod (p ^ α)) • A) ≤ polyRank (quadForm A) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  obtain ⟨v, F, hF⟩ := factorsThroughLinear_polyRank (quadForm A)
  let V : Matrix (Fin (polyRank (quadForm A))) (Fin n) (ZMod (p ^ α)) := Matrix.of v
  have hker : ∀ u : Fin n → ZMod (p ^ α), V *ᵥ u = 0 → ((2 : ZMod (p ^ α)) • A) *ᵥ u = 0 := by
    intro u hu
    have hVadd : ∀ x, (fun i => v i ⬝ᵥ (x + u)) = (fun i => v i ⬝ᵥ x) := fun x => by
      funext i
      have hui := congrFun hu i
      simp only [V, Matrix.mulVec, Matrix.of_apply, Pi.zero_apply] at hui
      rw [dotProduct_add, hui, add_zero]
    have hfu : quadForm A u = 0 := by
      have h0 : quadForm A 0 = 0 := by simp [quadForm_apply]
      rw [hF u, ← h0, hF 0]
      congr 1
      funext i
      have hui := congrFun hu i
      simpa [V, Matrix.mulVec, dotProduct] using hui
    have hbilin : ∀ x, x ⬝ᵥ (((2 : ZMod (p ^ α)) • A) *ᵥ u) = 0 := by
      intro x
      have hfx : quadForm A (x + u) = quadForm A x := by rw [hF (x + u), hVadd x, ← hF x]
      have hexp : quadForm A (x + u) =
          quadForm A x + quadForm A u + x ⬝ᵥ (((2 : ZMod (p ^ α)) • A) *ᵥ u) := by
        simp only [quadForm_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hsym : u ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ u) := by
          rw [dotProduct_comm, ← Matrix.vecMul_transpose, hsymm.eq, Matrix.dotProduct_mulVec]
        rw [hsym]
        ring
      rw [hfx, hfu, add_zero] at hexp
      have : quadForm A x + 0 = quadForm A x + x ⬝ᵥ (((2 : ZMod (p ^ α)) • A) *ᵥ u) := by
        simpa using hexp
      exact (add_left_cancel this).symm
    funext i
    simpa [dotProduct, Pi.single_apply, ite_mul, zero_mul] using hbilin (Pi.single i 1)
  have hrow_sub : rowSpace ((2 : ZMod (p ^ α)) • A) ≤ rowSpace V := by
    rintro _ ⟨x, rfl⟩
    refine mem_rowSpace_of_ker_subset (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero α hp.ne_zero))
      V _ fun u hu => ?_
    have h2u := hker u hu
    have h2Asymm : ((2 : ZMod (p ^ α)) • A).IsSymm := by
      ext i j; simp [Matrix.IsSymm.apply hsymm]
    rw [Matrix.mulVecLin_apply, h2Asymm.eq, ← Matrix.vecMul_transpose, h2Asymm.eq,
      ← Matrix.dotProduct_mulVec, h2u, dotProduct_zero]
  rw [← matrixRowRank_eq_matrixRank]
  exact (groupRank_le_of_le_primePow hp primePow_nsmul_zero hrow_sub).trans
    (by
      rw [← matrixRowRank_eq_groupRank_rowSpace, matrixRowRank_eq_matrixRank]
      exact matrixRank_le_rows hp V)

/-- **Proposition A.4 (`pr:rr`, odd prime powers)**: For any symmetric matrix `A` over
`ZMod (p ^ α)` with `p` an odd prime, `polyRank (quadForm A) = matrixRank A`. -/
theorem polyRank_quadForm_eq_matrixRank {p α n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ α))} (hsymm : A.IsSymm) :
    polyRank (quadForm A) = matrixRank A := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  refine le_antisymm (polyRank_quadForm_le_matrixRank hp hsymm) ?_
  have hcop : Nat.Coprime 2 (p ^ α) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_dvd_prime_iff_eq
      Nat.prime_two hp).mp h).symm).pow_right α
  have hunit : IsUnit (2 : ZMod (p ^ α)) := (ZMod.isUnit_iff_coprime 2 (p ^ α)).mpr hcop
  rcases hunit with ⟨u, hu⟩
  have hrow : colSpace ((2 : ZMod (p ^ α)) • A) = colSpace A := by
    ext y
    simp only [mem_colSpace_iff, Matrix.smul_mulVec]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(2 : ZMod (p ^ α)) • x, by rw [Matrix.mulVec_smul]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(u⁻¹ : (ZMod (p ^ α))ˣ).1 • x, ?_⟩
      rw [Matrix.mulVec_smul, smul_smul, ← hu]
      change (u * u⁻¹ : (ZMod (p ^ α))ˣ).1 • (A *ᵥ x) = A *ᵥ x
      simp
  have hrank : matrixRank ((2 : ZMod (p ^ α)) • A) = matrixRank A := by
    rw [matrixRank_eq_groupRank_colSpace, hrow, ← matrixRank_eq_groupRank_colSpace]
  rw [← hrank]
  exact matrixRank_two_smul_le_polyRank_quadForm hp hsymm

/-- **Compiling counterexample to Proposition A.4 (`appendix.tex:46-54`) at `p = 2`**:
Over `ZMod 4` (`p = 2, α = 2`), the quadratic form `f(x₀, x₁) = 2 x₀² + 2 x₁²` has all
coefficients divisible by `2` and symmetric matrix `A = diag(2, 2)`, yet
`f(x₀, x₁) = 2 (x₀ + x₁)²` so `polyRank f = 1 < 2 = matrixRank A`. -/
theorem propA4_even_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.diagonal ![2, 2]
    A.IsSymm ∧ (∀ i j, ∃ c : ZMod 4, A i j = 2 * c) ∧
      polyRank (quadForm A) = 1 ∧ matrixRank A = 2 := by
  intro A
  have hsymm : A.IsSymm := Matrix.isSymm_diagonal _
  have heven : ∀ i j, ∃ c : ZMod 4, A i j = 2 * c := fun i j => by
    fin_cases i <;> fin_cases j <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
  have hle1 : polyRank (quadForm A) ≤ 1 := by
    refine polyRank_le_of_factors ⟨fun _ => ![1, 1], fun t => 2 * (t 0) ^ 2, fun x => ?_⟩
    simp only [quadForm_apply, A, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have h4 : (4 : ZMod 4) = 0 := rfl
    calc
      x 0 * (2 * x 0) + x 1 * (2 * x 1)
          = 2 * (x 0 + x 1) ^ 2 - 4 * (x 0 * x 1) := by ring
      _ = 2 * (x 0 + x 1) ^ 2 := by rw [h4]; ring
  have hne0 : polyRank (quadForm A) ≠ 0 := by
    intro h0
    obtain ⟨v, F, hF⟩ := factorsThroughLinear_polyRank (quadForm A)
    have heq : quadForm A ![0, 0] = quadForm A ![1, 0] := by
      rw [hF ![0, 0], hF ![1, 0]]
      congr 1; funext i; exact (Nat.not_lt_zero i.1 (h0 ▸ i.2)).elim
    have hneq : quadForm A ![0, 0] ≠ quadForm A ![1, 0] := by decide
    exact hneq heq
  have hrankA : matrixRank A = 2 := by
    have hcard : Nat.card (pTorsion 2 (colSpace A)) = 2 ^ 2 := by
      let e : Fin 2 × Fin 2 ≃ pTorsion 2 (colSpace A) :=
        { toFun := fun ⟨a, b⟩ =>
            ⟨⟨![2 * (a.1 : ZMod 4), 2 * (b.1 : ZMod 4)],
              ⟨![(a.1 : ZMod 4), (b.1 : ZMod 4)], by
                funext i; fin_cases i <;> simp [A, Matrix.mulVec_diagonal]⟩⟩,
              Subtype.ext (funext fun i => by
                fin_cases i <;> fin_cases a <;> fin_cases b <;> decide)⟩
          invFun := fun z =>
            (if z.1.1 0 = 0 then 0 else 1, if z.1.1 1 = 0 then 0 else 1)
          left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> decide
          right_inv := fun ⟨⟨y, x, hx⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; funext i
            have h0 := congrFun hx.symm 0
            have h1 := congrFun hx.symm 1
            simp only [Matrix.mulVecLin_apply, A, Matrix.mulVec_diagonal,
              Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
            fin_cases i
            · change 2 * ((if y 0 = 0 then (0 : Fin 2) else 1).1 : ZMod 4) = y 0
              rw [h0]; generalize x 0 = t; fin_cases t <;> decide
            · change 2 * ((if y 1 = 0 then (0 : Fin 2) else 1).1 : ZMod 4) = y 1
              rw [h1]; generalize x 1 = t; fin_cases t <;> decide }
      rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin]
      norm_num
    have hpow := natCard_pTorsion_eq_pow_groupRank Nat.prime_two
      (primePow_addSubgroup_nsmul_zero (p := 2) (α := 2) (colSpace A))
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) (hcard.symm.trans hpow)).symm
  exact ⟨hsymm, heven, by omega, hrankA⟩

end Papers.arxiv_1509_08896
