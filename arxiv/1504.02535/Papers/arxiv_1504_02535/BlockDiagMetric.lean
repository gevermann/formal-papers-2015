module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Indranil Roy, Haradhan
   Kundu, "On super generalized recurrent manifolds", arXiv:1504.02535 (v1),
   https://arxiv.org/abs/1504.02535. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1504_02535.DiagMetric

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Block-Diagonal `2 × 2` Curvature and Covariant Derivative Helpers

Reusable coordinate-frame formulas for block-diagonal `2 × 2` metric blocks (`swapProdG` and
`hypG` hyperbolic blocks) on open subsets of `EuclideanSpace ℝ (Fin n)`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Topology

noncomputable section
section BlockDiag

variable {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}

theorem mvfderiv_coord_coordVec (k i : Fin n) (x : U) :
    mvfderiv (𝓡 n) (fun y : U ↦ y.1 k) x (coordVec U i x) = if i = k then 1 else 0 := by
  rw [mvfderiv_comp_subtype_val_coordVec U (F := fun z : EuclideanSpace ℝ (Fin n) ↦ z k)
    (fun _ ↦ rfl) (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt i]
  simp [EuclideanSpace.basisFun_apply, eq_comm]

theorem contMDiff_inv_const_mul_pow (c : ℝ) (m : ℕ) (k : Fin n)
    (hx : ∀ y : U, y.1 k ≠ 0) (hc : c ≠ 0) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ (c * y.1 k ^ m)⁻¹) :=
  (contMDiff_const.mul (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
    |>.contMDiff.comp (contMDiff_subtype_val (I := 𝓡 n) (U := U))).pow m)).inv₀
    fun y ↦ mul_ne_zero hc (pow_ne_zero m (hx y))

theorem mvfderiv_inv_const_mul_pow_coordVec (c : ℝ) (hc : c ≠ 0) (m : ℕ) (hm : m ≠ 0)
    (k i : Fin n) {x : U} (hx : x.1 k ≠ 0) : mvfderiv (𝓡 n) (fun y : U ↦ (c * y.1 k ^ m)⁻¹)
      x (coordVec U i x) = if i = k then -((m : ℝ) / (c * x.1 k ^ (m + 1))) else 0 := by
  rcases m with _ | p; · exact absurd rfl hm
  have hp := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := x.1)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (c * y k ^ (p + 1))⁻¹)
      ((-((↑(p + 1) : ℝ) / (c * x.1 k ^ (p + 1 + 1)))) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x.1 := by
    refine ((hasFDerivAt_inv (𝕜 := ℝ) (mul_ne_zero hc (pow_ne_zero (p + 1) hx))).comp x.1
      ((hp.pow (p + 1)).const_mul c)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      _root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    change c * (↑(p + 1) * x.1 k ^ p * v k) * (-((c * x.1 k ^ (p + 1)) ^ 2)⁻¹) =
      -(↑(p + 1) / (c * x.1 k ^ (p + 1 + 1))) * v k
    rw [mul_pow, sq, pow_succ (x.1 k) (p + 1), pow_succ (x.1 k) p]
    field_simp [hc, hx, pow_ne_zero p hx]
  rw [mvfderiv_comp_subtype_val_coordVec U (fun _ ↦ rfl) hfd i]
  simp only [_root_.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  change _ * ((EuclideanSpace.single i (1 : ℝ)) k) = _; by_cases hik : i = k <;> simp [hik, Ne.symm]

theorem mvfderiv_swapProd_curv_off (x : U) (u v t : Fin n) (hu : ∀ y : U, y.1 u ≠ 0)
    (hv : ∀ y : U, y.1 v ≠ 0) (htu : t ≠ u) (htv : t ≠ v) : mvfderiv (𝓡 n)
      (fun z : U ↦ (z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) x (coordVec U t x) = 0 := by
  have hs : (fun z : U ↦ (z.1 u + z.1 v) / (4 * z.1 u * z.1 v)) = (fun z ↦ (4 * z.1 v ^ 1)⁻¹) +
      (fun z ↦ (4 * z.1 u ^ 1)⁻¹) :=
    funext fun z ↦ by simp only [Pi.add_apply, pow_one]; field_simp [hu z, hv z]
  have hmd (k : Fin n) (hk : ∀ y : U, y.1 k ≠ 0) :=
    ((contMDiff_inv_const_mul_pow 4 1 k hk (by norm_num)) x).mdifferentiableAt (by simp)
  rw [hs, mvfderiv_add (hmd v hv) (hmd u hu), _root_.add_apply,
    mvfderiv_inv_const_mul_pow_coordVec 4 (by norm_num) 1 (by norm_num) v t (hv x),
    mvfderiv_inv_const_mul_pow_coordVec 4 (by norm_num) 1 (by norm_num) u t (hu x)]
  simp [htv, htu]

theorem diagChristoffel_off_block (w : Fin n → U → ℝ) (hderiv : ∀ (x : U) (i p : Fin n),
    p.1 / 2 ≠ i.1 / 2 → mvfderiv (𝓡 n) (w i) x (coordVec U p x) = 0)
    (x : U) {i j m : Fin n} (hblk : ¬(i.1 / 2 = j.1 / 2 ∧ i.1 / 2 = m.1 / 2)) :
    diagChristoffel U w x i j m = 0 := by
  have h1 : (if j = m then mvfderiv (𝓡 n) (w j) x (coordVec U i x) else 0) = 0 :=
    ite_eq_right_iff.mpr fun hjm ↦ by subst hjm; exact hderiv x j i fun h ↦ hblk ⟨h, h⟩
  have h2 : (if i = m then mvfderiv (𝓡 n) (w i) x (coordVec U j x) else 0) = 0 :=
    ite_eq_right_iff.mpr fun him ↦ by subst him; exact hderiv x i j fun h ↦ hblk ⟨h.symm, rfl⟩
  have h3 : (if i = j then mvfderiv (𝓡 n) (w i) x (coordVec U m x) else 0) = 0 :=
    ite_eq_right_iff.mpr fun hij ↦ by subst hij; exact hderiv x i m fun h ↦ hblk ⟨rfl, h.symm⟩
  simp only [diagChristoffel_def, h1, h2, h3, add_zero, sub_zero, zero_div]

theorem block2_pair_iff {p q u v : Fin n} (hpq : p ≠ q) (hu : u = p ∨ u = q)
    (hv : v = p ∨ v = q) : ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) ↔ u ≠ v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hpq, hpq.symm]

theorem block2_quad_of_pairs {p q a b c d : Fin n} (hpq : p.1 / 2 = q.1 / 2)
    (h1 : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) (h2 : (c = p ∧ d = q) ∨ (c = q ∧ d = p)) :
    a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpq]

theorem ite_block2_pair_zero {p q a b c d e : Fin n} (hpq : p.1 / 2 = q.1 / 2)
    (hblk : ¬(a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2 ∧ a.1 / 2 = e.1 / 2))
    (u₁ u₂ : ℝ) : (if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then if (c = p ∧ d = q) ∨ (c = q ∧ d = p)
      then if e = p then u₁ else if e = q then u₂ else 0 else 0 else 0) = 0 := by
  split_ifs with h1 h2 h3 h4 <;> try rfl
  · exact absurd (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpq, h3]) hblk
  · exact absurd (by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpq, h4]) hblk

theorem vec4_coordVec (y : U) (a b c d : Fin n) : (fun r ↦ coordVec U (![a, b, c, d] r) y)
    = ![coordVec U a y, coordVec U b y, coordVec U c y, coordVec U d y] := by
  ext r; fin_cases r <;> rfl

theorem vec4_coordVec_fun (y : U) (f : Fin 4 → Fin n) : ![coordVec U (f 0) y,
    coordVec U (f 1) y, coordVec U (f 2) y, coordVec U (f 3) y] = fun r ↦ coordVec U (f r) y := by
  ext r; fin_cases r <;> rfl

theorem vec5_snoc_coordVec (y : U) (a b c d e : Fin n) :
    ![coordVec U a y, coordVec U b y, coordVec U c y, coordVec U d y, coordVec U e y] =
      Fin.snoc (fun r ↦ coordVec U (![a, b, c, d] r) y) (coordVec U e y) := by
  ext r; fin_cases r <;> rfl

theorem fun_update_vec4 (y : U) (a b c d m : Fin n) (r : Fin 4) :
    (fun j ↦ coordVec U (Function.update ![a, b, c, d] r m j) y) = match r with
      | 0 => ![coordVec U m y, coordVec U b y, coordVec U c y, coordVec U d y]
      | 1 => ![coordVec U a y, coordVec U m y, coordVec U c y, coordVec U d y]
      | 2 => ![coordVec U a y, coordVec U b y, coordVec U m y, coordVec U d y]
      | 3 => ![coordVec U a y, coordVec U b y, coordVec U c y, coordVec U m y] := by
  fin_cases r <;> ext j <;> fin_cases j <;> rfl

theorem fun_update_vec2 (y : U) (a b m : Fin n) (r : Fin 2) :
    (fun j ↦ coordVec U (Function.update ![a, b] r m j) y) = match r with
      | 0 => ![coordVec U m y, coordVec U b y] | 1 => ![coordVec U a y, coordVec U m y] := by
  fin_cases r <;> ext j <;> fin_cases j <;> rfl

/-- Predicate asserting that `Γ` gives the coordinate Christoffel symbols of `g`. -/
@[expose] def IsCoordChristoffel (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U))
    (Γ : U → Fin n → Fin n → Fin n → ℝ) : Prop := ∀ (x : U) (i j : Fin n),
  g.leviCivitaConnection (coordVec U j) x (coordVec U i x) = ∑ m, Γ x i j m • coordVec U m x

/-- Predicate asserting that all curvature components crossing `2 × 2` blocks vanish. -/
@[expose] def RiemannBlockVanish (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) : Prop :=
  ∀ (y : U) (p q r s : Fin n), ¬(p.1 / 2 = q.1 / 2 ∧ p.1 / 2 = r.1 / 2 ∧ p.1 / 2 = s.1 / 2) →
    evalCovTensor0 (riemannField g y) ![coordVec U p y, coordVec U q y, coordVec U r y,
      coordVec U s y] = 0

/-- Predicate asserting that `{p, q}` forms a complete `2`-element coordinate block. -/
@[expose] def IsBlock2 (p q : Fin n) : Prop :=
  p ≠ q ∧ p.1 / 2 = q.1 / 2 ∧ ∀ k : Fin n, k.1 / 2 = p.1 / 2 → k = p ∨ k = q

theorem isBlock2_pair {p q : Fin n} (hpq : p.1 + 1 = q.1) (hp : p.1 % 2 = 0) :
    IsBlock2 p q :=
  ⟨fun h ↦ by omega, by omega, fun k hk ↦ (by omega : k.1 = p.1 ∨ k.1 = q.1).imp Fin.ext Fin.ext⟩

theorem riemann_nonzero_block (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U))
    (hR : RiemannBlockVanish g) {x : U} {p q r s : Fin n} (h : evalCovTensor0 (riemannField g x)
      ![coordVec U p x, coordVec U q x, coordVec U r x, coordVec U s x] ≠ 0) :
    p.1 / 2 = q.1 / 2 ∧ p.1 / 2 = r.1 / 2 ∧ p.1 / 2 = s.1 / 2 :=
  by_contra fun hnb ↦ h (hR x p q r s hnb)

theorem block2_match_antisymm (F : Fin n → Fin n → Fin n → Fin n → ℝ)
    (h01 : ∀ a b c d, F b a c d = -F a b c d) (h23 : ∀ a b c d, F a b d c = -F a b c d)
    {p q : Fin n} (hpq : IsBlock2 p q) {val negval : ℝ} (hnv : -val = negval)
    (hval : F p q p q = val) {a b c d : Fin n} (hblk : a.1 / 2 = p.1 / 2 ∧ b.1 / 2 = p.1 / 2 ∧
      c.1 / 2 = p.1 / 2 ∧ d.1 / 2 = p.1 / 2) : F a b c d =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then if (c = p ∧ d = q) ∨ (c = q ∧ d = p) then
        (if a = c then val else negval) else 0 else 0 := by
  have ha := hpq.2.2 a hblk.1; have hb := hpq.2.2 b hblk.2.1
  have hc := hpq.2.2 c hblk.2.2.1; have hd := hpq.2.2 d hblk.2.2.2
  simp_rw [block2_pair_iff hpq.1 ha hb, block2_pair_iff hpq.1 hc hd]
  by_cases hab : a = b
  · subst hab; have := h01 a a c d; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; linarith
  · by_cases hcd : c = d
    · subst hcd; have := h23 a b c c
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, ite_self]; linarith
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        rcases hd with rfl | rfl <;> try (first | exact absurd rfl hab | exact absurd rfl hcd)
      · rw [hval]; simp [hab]
      · rw [h23, hval, hnv]; simp [hab, hcd]
      · rw [h01, hval, hnv]; simp [hab, hcd]
      · rw [h01, h23, hval]; simp [hab]

theorem riemann_block2_match (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U))
    (x : U) {p q : Fin n} (hpq : IsBlock2 p q) {val negval : ℝ} (hnv : -val = negval)
    (hval : evalCovTensor0 (riemannField g x) ![coordVec U p x, coordVec U q x, coordVec U p x,
      coordVec U q x] = val) {a b c d : Fin n} (hblk : a.1 / 2 = p.1 / 2 ∧ b.1 / 2 = p.1 / 2 ∧
      c.1 / 2 = p.1 / 2 ∧ d.1 / 2 = p.1 / 2) : evalCovTensor0 (riemannField g x)
        ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x] =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then if (c = p ∧ d = q) ∨ (c = q ∧ d = p) then
        (if a = c then val else negval) else 0 else 0 :=
  block2_match_antisymm (fun u v s t ↦ evalCovTensor0 (riemannField g x) ![coordVec U u x,
      coordVec U v x, coordVec U s x, coordVec U t x])
    (fun _ _ _ _ ↦ coord_riemann_swap01 U g x _ _ _ _)
    (fun _ _ _ _ ↦ coord_riemann_swap23 U g x _ _ _ _) hpq hnv hval hblk

theorem riemann_self01 (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) (x : U)
    (u v w : TangentSpace (𝓡 n) x) : evalCovTensor0 (riemannField g x) ![u, u, v, w] = 0 := by
  linarith [coord_riemann_swap01 U g x u u v w]

theorem riemann_self23 (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) (x : U)
    (u v w : TangentSpace (𝓡 n) x) : evalCovTensor0 (riemannField g x) ![u, v, w, w] = 0 := by
  linarith [coord_riemann_swap23 U g x u v w w]

theorem evalCovTensor0_riemannField_block_vanish {w : Fin n → U → ℝ}
    {hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)} {hnz : ∀ i x, w i x ≠ 0}
    {Γ : U → Fin n → Fin n → Fin n → ℝ}
    (hΓ_smooth : ∀ i j m, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Γ y i j m))
    (hΓ : IsCoordChristoffel (diagMetric U w hw hnz) Γ)
    (hΓ_block : ∀ x i j m, Γ x i j m ≠ 0 → i.1 / 2 = j.1 / 2 ∧ i.1 / 2 = m.1 / 2)
    (hΓ_deriv : ∀ x i j m p, p.1 / 2 ≠ i.1 / 2 →
      mvfderiv (𝓡 n) (fun y ↦ Γ y i j m) x (coordVec U p x) = 0) (x : U) {a b c d : Fin n}
    (hblk : ¬(a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2)) :
    evalCovTensor0 (riemannField (diagMetric U w hw hnz) x)
      ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x] = 0 := by
  rw [evalCovTensor0_riemannField_diag_of_christoffel U w hw hnz Γ hΓ_smooth hΓ]
  have hder (p q r s : Fin n)
      (h4 : ¬(p.1 / 2 = q.1 / 2 ∧ p.1 / 2 = r.1 / 2 ∧ p.1 / 2 = s.1 / 2)) :
      mvfderiv (𝓡 n) (fun y ↦ Γ y q r s) x (coordVec U p x) = 0 := by
    by_cases hqrs : q.1 / 2 = r.1 / 2 ∧ q.1 / 2 = s.1 / 2
    · exact hΓ_deriv x q r s p fun h ↦ h4 ⟨h, h.trans hqrs.1, h.trans hqrs.2⟩
    · rw [show (fun y ↦ Γ y q r s) = fun _ ↦ 0 from funext fun y ↦ by_contra fun hne ↦
        hqrs (hΓ_block y q r s hne), mvfderiv_const, _root_.zero_apply]
  have hmul (p q r t u : Fin n) (h : ¬(p.1 / 2 = r.1 / 2 ∧ p.1 / 2 = q.1 / 2 ∧
      p.1 / 2 = u.1 / 2)) : Γ x p q t * Γ x r t u = 0 := by
    by_contra hne; obtain ⟨hpq, hpt⟩ := hΓ_block x p q t (left_ne_zero_of_mul hne)
    obtain ⟨hrt, hru⟩ := hΓ_block x r t u (right_ne_zero_of_mul hne)
    exact h ⟨hpt.trans hrt.symm, hpq, (hpt.trans hrt.symm).trans hru⟩
  have hsum (m : Fin n) : Γ x b c m * Γ x a m d - Γ x a c m * Γ x b m d = 0 := by
    rw [hmul b c a m d fun ⟨h1, h2, h3⟩ ↦ hblk ⟨h1.symm, h1.symm.trans h2, h1.symm.trans h3⟩,
      hmul a c b m d hblk, sub_zero]
  simp [hder a b c d hblk, hder b a c d fun ⟨hba, hbc, hbd⟩ ↦
    hblk ⟨hba.symm, hba.symm.trans hbc, hba.symm.trans hbd⟩, hsum]

theorem sum_eq_add_pair {f : Fin n → ℝ} {p q : Fin n} (hpq : p ≠ q)
    (hf : ∀ m, m ≠ p → m ≠ q → f m = 0) : (∑ m : Fin n, f m) = f p + f q := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p), ← Finset.add_sum_erase
    (Finset.univ.erase p) f (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.sum_eq_zero, add_zero]
  exact fun m hm ↦ hf m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    (Finset.mem_erase.mp hm).1

theorem riemann_swapProdBlock {w : Fin n → U → ℝ}
    {hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)} {hnz : ∀ i x, w i x ≠ 0}
    {Γ : U → Fin n → Fin n → Fin n → ℝ}
    (hΓ_smooth : ∀ i j m, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Γ y i j m))
    (hΓ : IsCoordChristoffel (diagMetric U w hw hnz) Γ) (x : U) {p q : Fin n} (hpq : p ≠ q)
    (hxp : x.1 p ≠ 0) (hxq : x.1 q ≠ 0) (hwq : w q x = x.1 p)
    (hΓ1 : (fun y ↦ Γ y q p q) = fun y ↦ (2 * y.1 p ^ 1)⁻¹)
    (hΓ2 : (fun y ↦ Γ y p p q) = -(fun y ↦ (2 * y.1 p ^ 1)⁻¹))
    (hΓp : Γ x q p p = (2 * x.1 q)⁻¹ ∧ Γ x p p p = 0 ∧ Γ x p q q = (2 * x.1 p)⁻¹ ∧
      Γ x q q q = 0) (hΓ_zero : ∀ m, m ≠ p → m ≠ q →
      Γ x q p m * Γ x p m q - Γ x p p m * Γ x q m q = 0) :
    evalCovTensor0 (riemannField (diagMetric U w hw hnz) x) ![coordVec U p x, coordVec U q x,
      coordVec U p x, coordVec U q x] = -(x.1 p + x.1 q) / (4 * x.1 p * x.1 q) := by
  rw [evalCovTensor0_riemannField_diag_of_christoffel U w hw hnz Γ hΓ_smooth hΓ, hΓ1, hΓ2,
    mvfderiv_neg, _root_.neg_apply, mvfderiv_inv_const_mul_pow_coordVec 2 (by norm_num) 1
    (by norm_num) p p hxp, mvfderiv_inv_const_mul_pow_coordVec 2 (by norm_num) 1 (by norm_num)
    p q hxp, sum_eq_add_pair hpq hΓ_zero, hwq]
  have h1 : Γ x q p q = (2 * x.1 p)⁻¹ := by simpa only [pow_one] using congrFun hΓ1 x
  have h2 : Γ x p p q = -(2 * x.1 p)⁻¹ := by
    simpa only [Pi.neg_apply, pow_one] using congrFun hΓ2 x
  rcases hΓp with ⟨hqp, hpp, hpq', hqqq⟩
  rw [h1, h2, hqp, hpp, hpq', hqqq]; simp only [↓reduceIte, hpq.symm, Nat.cast_one]
  field_simp [hxp, hxq]; ring

theorem riemann_hypBlock {w : Fin n → U → ℝ}
    {hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)} {hnz : ∀ i x, w i x ≠ 0}
    {Γ : U → Fin n → Fin n → Fin n → ℝ}
    (hΓ_smooth : ∀ i j m, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Γ y i j m))
    (hΓ : IsCoordChristoffel (diagMetric U w hw hnz) Γ) (x : U) {p q : Fin n} (hpq : p ≠ q)
    (hxp : x.1 p ≠ 0) (hwq : w q x = (x.1 p ^ 2)⁻¹)
    (hΓ1 : (fun y ↦ Γ y q p q) = -(fun y ↦ (1 * y.1 p ^ 1)⁻¹))
    (hΓ2 : (fun y ↦ Γ y p p q) = fun _ ↦ 0)
    (hΓv : Γ x q p p = 0 ∧ Γ x p p p = -(x.1 p)⁻¹ ∧ Γ x p q q = -(x.1 p)⁻¹ ∧ Γ x q q q = 0)
    (hΓ_zero : ∀ m, m ≠ p → m ≠ q → Γ x q p m * Γ x p m q - Γ x p p m * Γ x q m q = 0) :
    evalCovTensor0 (riemannField (diagMetric U w hw hnz) x)
        ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x] = (x.1 p ^ 4)⁻¹ := by
  rw [evalCovTensor0_riemannField_diag_of_christoffel U w hw hnz Γ hΓ_smooth hΓ, hΓ1, hΓ2,
    mvfderiv_neg, _root_.neg_apply, mvfderiv_inv_const_mul_pow_coordVec 1 (by norm_num) 1
    (by norm_num) p p hxp, mvfderiv_const, _root_.zero_apply, sum_eq_add_pair hpq hΓ_zero, hwq]
  have h1 : Γ x q p q = -(x.1 p)⁻¹ := by
    simpa only [Pi.neg_apply, one_mul, pow_one] using congrFun hΓ1 x
  rcases hΓv with ⟨hqp, hpp, hpq', hqqq⟩; rw [h1, congrFun hΓ2 x, hqp, hpp, hpq', hqqq]
  simp only [↓reduceIte, Nat.cast_one]; field_simp [hxp]; ring

theorem ricci_block2_off {w : Fin n → U → ℝ} {hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)}
    {hnz : ∀ i x, w i x ≠ 0} (hR_block : RiemannBlockVanish (diagMetric U w hw hnz)) (x : U)
    {a b : Fin n} (hab : a ≠ b) : evalCovTensor0 (ricciField (diagMetric U w hw hnz) x)
      ![coordVec U a x, coordVec U b x] = 0 := by
  rw [evalCovTensor0_ricciField_diag]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hia : i = a; · subst hia; rw [riemann_self01, mul_zero]
  · by_cases hib : i = b; · subst hib; rw [riemann_self23, mul_zero]
    · rw [hR_block x i a b i fun ⟨h1, h2, _⟩ ↦ by
        rcases (by omega : i.1 = a.1 ∨ i.1 = b.1 ∨ a.1 = b.1) with h | h | h
        exacts [hia (Fin.ext h), hib (Fin.ext h), hab (Fin.ext h)], mul_zero]

theorem ricci_block2_diag {w : Fin n → U → ℝ} {hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)}
    {hnz : ∀ i x, w i x ≠ 0} (hR_block : RiemannBlockVanish (diagMetric U w hw hnz)) (x : U)
    {p q : Fin n} (hpq : IsBlock2 p q) :
    evalCovTensor0 (ricciField (diagMetric U w hw hnz) x) ![coordVec U p x, coordVec U p x] =
      -(w q x)⁻¹ * evalCovTensor0 (riemannField (diagMetric U w hw hnz) x)
        ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x] ∧
    evalCovTensor0 (ricciField (diagMetric U w hw hnz) x) ![coordVec U q x, coordVec U q x] =
      -(w p x)⁻¹ * evalCovTensor0 (riemannField (diagMetric U w hw hnz) x)
        ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x] := by
  let g := diagMetric U w hw hnz
  have hsum (a o : Fin n) (ha : a = p ∨ a = q) (ho : o = p ∨ o = q) (hao : a ≠ o) :
      evalCovTensor0 (ricciField g x) ![coordVec U a x, coordVec U a x] = (w o x)⁻¹ *
        evalCovTensor0 (riemannField g x) ![coordVec U o x, coordVec U a x, coordVec U a x,
          coordVec U o x] := by
    rw [evalCovTensor0_ricciField_diag]
    refine Finset.sum_eq_single o (fun k _ hko ↦ ?_) (fun h ↦ absurd (Finset.mem_univ o) h)
    by_cases hka : k = a; · subst hka; rw [riemann_self01, mul_zero]
    · refine mul_eq_zero_of_right _ (hR_block x k a a k fun ⟨h1, _⟩ ↦ ?_)
      have hap : a.1 / 2 = p.1 / 2 := by rcases ha with rfl | rfl <;> [rfl; exact hpq.2.1.symm]
      rcases hpq.2.2 k (h1.trans hap) with rfl | rfl <;> rcases ha with rfl | rfl <;>
        rcases ho with rfl | rfl <;> first | exact hka rfl | exact hko rfl | exact hao rfl
  exact ⟨by rw [hsum p q (Or.inl rfl) (Or.inr rfl) hpq.1, coord_riemann_swap01]; ring,
    by rw [hsum q p (Or.inr rfl) (Or.inl rfl) hpq.1.symm, coord_riemann_swap23]; ring⟩

theorem covDeriv_riemann_perm_neg
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) {Γ} (hΓ : IsCoordChristoffel g Γ)
    (σ : Equiv.Perm (Fin 4)) (hσ : ∀ (y : U) (f : Fin 4 → Fin n), evalCovTensor0
      (riemannField g y) (fun r ↦ coordVec U (f (σ r)) y) = -evalCovTensor0 (riemannField g y)
      (fun r ↦ coordVec U (f r) y)) (x : U) (f : Fin 4 → Fin n) (e : Fin n) :
    evalCovTensor0 (covDerivField g (riemannField g) x) (Fin.snoc
        (α := fun _ ↦ TangentSpace (𝓡 n) x) (fun r ↦ coordVec U (f (σ r)) x) (coordVec U e x)) =
      -evalCovTensor0 (covDerivField g (riemannField g) x) (Fin.snoc
        (α := fun _ ↦ TangentSpace (𝓡 n) x) (fun r ↦ coordVec U (f r) x) (coordVec U e x)) := by
  rw [covDeriv_coordVec_of_christoffel U g Γ hΓ (isSmooth_riemannField U g),
    covDeriv_coordVec_of_christoffel U g Γ hΓ (isSmooth_riemannField U g),
    show (fun y ↦ evalCovTensor0 (riemannField g y) (fun r ↦ coordVec U (f (σ r)) y)) =
      -(fun y ↦ evalCovTensor0 (riemannField g y) (fun r ↦ coordVec U (f r) y)) from
      funext fun y ↦ hσ y f, mvfderiv_neg, _root_.neg_apply]
  have hupd (r : Fin 4) (m : Fin n) : (fun j ↦ coordVec U (Function.update (fun i ↦ f (σ i)) r
      m j) x) = fun j ↦ coordVec U (Function.update f (σ r) m (σ j)) x := by
    ext j; by_cases hj : j = r <;> simp [hj, σ.injective.eq_iff]
  simp_rw [hupd, hσ x, mul_neg, Finset.sum_neg_distrib]
  rw [Equiv.sum_comp σ (fun r ↦ ∑ m : Fin n, Γ x e (f r) m *
    evalCovTensor0 (riemannField g x) (fun j ↦ coordVec U (Function.update f r m j) x))]; ring

theorem covDeriv_riemann_block2_match
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) {Γ} (hΓ : IsCoordChristoffel g Γ)
    (x : U) {p q e : Fin n} (hpq : IsBlock2 p q) (he : e.1 / 2 = p.1 / 2) {vp nvp vq nvq : ℝ}
    (hvp : evalCovTensor0 (covDerivField g (riemannField g) x)
      ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x, coordVec U p x] = vp)
    (hvq : evalCovTensor0 (covDerivField g (riemannField g) x)
      ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x, coordVec U q x] = vq)
    (hnp : -vp = nvp) (hnq : -vq = nvq) {a b c d : Fin n}
    (hblk : a.1 / 2 = p.1 / 2 ∧ b.1 / 2 = p.1 / 2 ∧ c.1 / 2 = p.1 / 2 ∧ d.1 / 2 = p.1 / 2) :
    evalCovTensor0 (covDerivField g (riemannField g) x)
        ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x, coordVec U e x] =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then if (c = p ∧ d = q) ∨ (c = q ∧ d = p) then
        if e = p then (if a = c then vp else nvp) else if e = q then (if a = c then vq else nvq)
        else 0 else 0 else 0 := by
  have hswap (σ : Equiv.Perm (Fin 4)) (hσ : ∀ (y : U) (f : Fin 4 → Fin n), evalCovTensor0
      (riemannField g y) (fun r ↦ coordVec U (f (σ r)) y) = -evalCovTensor0 (riemannField g y)
      (fun r ↦ coordVec U (f r) y)) (f : Fin 4 → Fin n) : evalCovTensor0 (covDerivField g
      (riemannField g) x) ![coordVec U (f (σ 0)) x, coordVec U (f (σ 1)) x,
      coordVec U (f (σ 2)) x, coordVec U (f (σ 3)) x, coordVec U e x] = -evalCovTensor0
      (covDerivField g (riemannField g) x) ![coordVec U (f 0) x, coordVec U (f 1) x,
      coordVec U (f 2) x, coordVec U (f 3) x, coordVec U e x] := by
    rw [vec5_snoc_coordVec, vec5_snoc_coordVec, show (fun r ↦ coordVec U (![f (σ 0), f (σ 1),
      f (σ 2), f (σ 3)] r) x) = fun r ↦ coordVec U (f (σ r)) x from by ext r; fin_cases r <;> rfl,
      show (fun r ↦ coordVec U (![f 0, f 1, f 2, f 3] r) x) = fun r ↦ coordVec U (f r) x from by
      ext r; fin_cases r <;> rfl]; exact covDeriv_riemann_perm_neg g hΓ σ hσ x f e
  have h01 (u v s t : Fin n) := hswap (Equiv.swap (0 : Fin 4) 1) (fun y f ↦ by
    rw [← vec4_coordVec_fun y f, show (fun r ↦ coordVec U (f (Equiv.swap (0 : Fin 4) 1 r)) y) =
      ![coordVec U (f 1) y, coordVec U (f 0) y, coordVec U (f 2) y, coordVec U (f 3) y] from by
      ext r; fin_cases r <;> rfl]; exact coord_riemann_swap01 U g y _ _ _ _) ![u, v, s, t]
  have h23 (u v s t : Fin n) := hswap (Equiv.swap (2 : Fin 4) 3) (fun y f ↦ by
    rw [← vec4_coordVec_fun y f, show (fun r ↦ coordVec U (f (Equiv.swap (2 : Fin 4) 3 r)) y) =
      ![coordVec U (f 0) y, coordVec U (f 1) y, coordVec U (f 3) y, coordVec U (f 2) y] from by
      ext r; fin_cases r <;> rfl]; exact coord_riemann_swap23 U g y _ _ _ _) ![u, v, s, t]
  rcases hpq.2.2 e he with rfl | rfl
  · simp only [↓reduceIte]; exact block2_match_antisymm _ h01 h23 hpq hnp hvp hblk
  · simp only [hpq.1.symm, ↓reduceIte]; exact block2_match_antisymm _ h01 h23 hpq hnq hvq hblk

theorem covDeriv_riemann_diag_pair_sum
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) {Γ} (hΓ : IsCoordChristoffel g Γ)
    (x : U) {p q c : Fin n} {Rval : ℝ} (hpq : IsBlock2 p q) (hR_block : RiemannBlockVanish g)
    (hR_diag : evalCovTensor0 (riemannField g x)
      ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x] = Rval) :
    evalCovTensor0 (covDerivField g (riemannField g) x)
        ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x, coordVec U c x] =
      mvfderiv (𝓡 n) (fun y ↦ evalCovTensor0 (riemannField g y)
          ![coordVec U p y, coordVec U q y, coordVec U p y, coordVec U q y]) x
          (coordVec U c x) - 2 * (Γ x c p p + Γ x c q q) * Rval := by
  rw [vec5_snoc_coordVec, covDeriv_coordVec_of_christoffel U g Γ hΓ (isSmooth_riemannField U g)]
  simp_rw [vec4_coordVec]; rw [Fin.sum_univ_four]
  have hzero (r : Fin 4) (m : Fin n) (hm : m ≠ ![p, q, p, q] r) : evalCovTensor0
      (riemannField g x) (fun j ↦ coordVec U (Function.update ![p, q, p, q] r m j) x) = 0 := by
    by_contra hne
    have hnp {u v s t : Fin n} (h : evalCovTensor0 (riemannField g x) ![coordVec U u x,
        coordVec U v x, coordVec U s x, coordVec U t x] ≠ 0) :
        u ≠ v ∧ s ≠ t ∧ u.1 / 2 = v.1 / 2 ∧ u.1 / 2 = s.1 / 2 ∧ u.1 / 2 = t.1 / 2 :=
      ⟨fun h' ↦ h (h' ▸ riemann_self01 g x _ _ _),
        fun h' ↦ h (h' ▸ riemann_self23 g x _ _ _), riemann_nonzero_block g hR_block h⟩
    fin_cases r <;> simp only [fun_update_vec4] at hne <;>
      obtain ⟨huv, hst, h1, h2, h3⟩ := hnp hne
    · rcases hpq.2.2 m (h1.trans hpq.2.1.symm) with rfl | rfl <;> simp_all
    · rcases hpq.2.2 m h1.symm with rfl | rfl <;> simp_all
    · rcases hpq.2.2 m h2.symm with rfl | rfl <;> simp_all
    · rcases hpq.2.2 m h3.symm with rfl | rfl <;> simp_all
  have hsum (r : Fin 4) : (∑ m : Fin n, Γ x c (![p, q, p, q] r) m * evalCovTensor0
      (riemannField g x) (fun j ↦ coordVec U (Function.update ![p, q, p, q] r m j) x)) =
      Γ x c (![p, q, p, q] r) (![p, q, p, q] r) * Rval := by
    rw [Finset.sum_eq_single (![p, q, p, q] r) (fun m _ hm ↦ by rw [hzero r m hm, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), show (fun j ↦ coordVec U (Function.update ![p, q, p,
      q] r (![p, q, p, q] r) j) x) = ![coordVec U p x, coordVec U q x, coordVec U p x,
      coordVec U q x] from by ext j; rw [Function.update_eq_self]; fin_cases j <;> rfl, hR_diag]
  rw [hsum 0, hsum 1, hsum 2, hsum 3]
  change _ - (Γ x c p p * Rval + Γ x c q q * Rval + Γ x c p p * Rval + Γ x c q q * Rval) = _
  ring

theorem covDeriv_riemann_swapProdBlock_match
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) {Γ} (hΓ : IsCoordChristoffel g Γ)
    (x : U) {p q a b c d e : Fin n} (hpq : IsBlock2 p q) (hp_nz : ∀ y : U, y.1 p ≠ 0)
    (hq_nz : ∀ y : U, y.1 q ≠ 0) (hR_fun : (fun y ↦ evalCovTensor0 (riemannField g y)
      ![coordVec U p y, coordVec U q y, coordVec U p y, coordVec U q y]) =
      fun y ↦ -(y.1 p + y.1 q) / (4 * y.1 p * y.1 q)) (hR_block : RiemannBlockVanish g)
    (hΓp : Γ x p p p = 0 ∧ Γ x p q q = (2 * x.1 p)⁻¹)
    (hΓq : Γ x q p p = (2 * x.1 q)⁻¹ ∧ Γ x q q q = 0) (hblk : a.1 / 2 = p.1 / 2 ∧
      b.1 / 2 = p.1 / 2 ∧ c.1 / 2 = p.1 / 2 ∧ d.1 / 2 = p.1 / 2 ∧ e.1 / 2 = p.1 / 2) :
    evalCovTensor0 (covDerivField g (riemannField g) x)
        ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x, coordVec U e x] =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then if (c = p ∧ d = q) ∨ (c = q ∧ d = p) then
        if e = p then if a = c then (x.1 p + 2 * x.1 q) / (4 * x.1 p ^ 2 * x.1 q)
          else -(x.1 p + 2 * x.1 q) / (4 * x.1 p ^ 2 * x.1 q)
        else if e = q then if a = c then (2 * x.1 p + x.1 q) / (4 * x.1 p * x.1 q ^ 2)
          else -(2 * x.1 p + x.1 q) / (4 * x.1 p * x.1 q ^ 2) else 0 else 0 else 0 := by
  have hbase (r : Fin n) (hr : r = p ∨ r = q) :
      evalCovTensor0 (covDerivField g (riemannField g) x)
        ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x, coordVec U r x] =
      if r = p then (x.1 p + 2 * x.1 q) / (4 * x.1 p ^ 2 * x.1 q)
      else (2 * x.1 p + x.1 q) / (4 * x.1 p * x.1 q ^ 2) := by
    rw [covDeriv_riemann_diag_pair_sum g hΓ x hpq hR_block (congrFun hR_fun x), hR_fun]
    have hsplit : (fun y : U ↦ -(y.1 p + y.1 q) / (4 * y.1 p * y.1 q)) =
        -(fun z ↦ (4 * z.1 q ^ 1)⁻¹) + -(fun z ↦ (4 * z.1 p ^ 1)⁻¹) := by
      ext y; simp only [Pi.add_apply, Pi.neg_apply, pow_one]; field_simp [hp_nz y, hq_nz y]; ring
    have hmd (k : Fin n) (hk : ∀ y : U, y.1 k ≠ 0) :
        MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (-(fun z : U ↦ (4 * z.1 k ^ 1)⁻¹)) x :=
      (((contMDiff_inv_const_mul_pow 4 1 k hk (by norm_num)).neg) x).mdifferentiableAt (by simp)
    have hder (k : Fin n) (hk : ∀ y : U, y.1 k ≠ 0) : mvfderiv (𝓡 n)
        (-(fun z : U ↦ (4 * z.1 k ^ 1)⁻¹)) x (coordVec U r x) =
        if r = k then (4 * x.1 k ^ 2)⁻¹ else 0 := by
      rw [mvfderiv_neg, _root_.neg_apply,
        mvfderiv_inv_const_mul_pow_coordVec 4 (by norm_num) 1 (by norm_num) k r (hk x)]
      split_ifs <;> ring
    rw [hsplit, mvfderiv_add (hmd q hq_nz) (hmd p hp_nz), _root_.add_apply, hder q hq_nz,
      hder p hp_nz]
    rcases hr with rfl | rfl
    · rw [hΓp.1, hΓp.2]; simp only [↓reduceIte, hpq.1]; field_simp [hp_nz x, hq_nz x]; ring
    · rw [hΓq.1, hΓq.2]; simp only [↓reduceIte, hpq.1.symm]; field_simp [hp_nz x, hq_nz x]; ring
  have hvp := hbase p (Or.inl rfl); simp only [↓reduceIte] at hvp
  have hvq := hbase q (Or.inr rfl); simp only [hpq.1.symm, ↓reduceIte] at hvq
  exact covDeriv_riemann_block2_match g hΓ x hpq hblk.2.2.2.2 hvp hvq (by ring) (by ring)
    ⟨hblk.1, hblk.2.1, hblk.2.2.1, hblk.2.2.2.1⟩

theorem covDeriv_riemann_hypBlock_match
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) {Γ} (hΓ : IsCoordChristoffel g Γ)
    (x : U) {p q a b c d e : Fin n} (hpq : IsBlock2 p q) (hp_nz : ∀ y : U, y.1 p ≠ 0)
    (hR_fun : (fun y ↦ evalCovTensor0 (riemannField g y)
      ![coordVec U p y, coordVec U q y, coordVec U p y, coordVec U q y]) =
      fun y ↦ (1 * y.1 p ^ 4)⁻¹) (hR_block : RiemannBlockVanish g)
    (hΓp : Γ x p p p = -(x.1 p)⁻¹ ∧ Γ x p q q = -(x.1 p)⁻¹) (hΓq : Γ x q p p = 0 ∧ Γ x q q q = 0)
    (hblk : a.1 / 2 = p.1 / 2 ∧ b.1 / 2 = p.1 / 2 ∧ c.1 / 2 = p.1 / 2 ∧
      d.1 / 2 = p.1 / 2 ∧ e.1 / 2 = p.1 / 2) :
    evalCovTensor0 (covDerivField g (riemannField g) x)
      ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x, coordVec U e x] = 0 := by
  have hbase (r : Fin n) (hr : r = p ∨ r = q) :
      evalCovTensor0 (covDerivField g (riemannField g) x)
        ![coordVec U p x, coordVec U q x, coordVec U p x, coordVec U q x, coordVec U r x] = 0 := by
    rw [covDeriv_riemann_diag_pair_sum g hΓ x hpq hR_block (congrFun hR_fun x), hR_fun,
      mvfderiv_inv_const_mul_pow_coordVec 1 (by norm_num) 4 (by norm_num) p r (hp_nz x)]
    rcases hr with rfl | rfl
    · rw [hΓp.1, hΓp.2]; simp only [↓reduceIte, Nat.cast_ofNat, one_mul]
      field_simp [hp_nz x]; ring
    · rw [hΓq.1, hΓq.2]; simp only [hpq.1.symm, ↓reduceIte]; ring
  rw [covDeriv_riemann_block2_match g hΓ x hpq hblk.2.2.2.2 (hbase p (Or.inl rfl))
    (hbase q (Or.inr rfl)) neg_zero neg_zero ⟨hblk.1, hblk.2.1, hblk.2.2.1, hblk.2.2.2.1⟩]
  split_ifs <;> rfl

theorem evalCovTensor0_covDerivField_riemannField_block_vanish
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) {Γ} (hΓ : IsCoordChristoffel g Γ)
    (hΓ_block : ∀ x i j m, Γ x i j m ≠ 0 → i.1 / 2 = j.1 / 2 ∧ i.1 / 2 = m.1 / 2)
    (hR_block : RiemannBlockVanish g)
    (hR_deriv : ∀ (y : U) (p q r s t : Fin n), p.1 / 2 = q.1 / 2 → p.1 / 2 = r.1 / 2 →
      p.1 / 2 = s.1 / 2 → t.1 / 2 ≠ p.1 / 2 → mvfderiv (𝓡 n) (fun z ↦ evalCovTensor0
        (riemannField g z) ![coordVec U p z, coordVec U q z, coordVec U r z, coordVec U s z])
        y (coordVec U t y) = 0) (x : U) {a b c d e : Fin n}
    (hblk : ¬(a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2 ∧ a.1 / 2 = e.1 / 2)) :
    evalCovTensor0 (covDerivField g (riemannField g) x)
      ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x, coordVec U e x] = 0 := by
  rw [vec5_snoc_coordVec, covDeriv_coordVec_of_christoffel U g Γ hΓ (isSmooth_riemannField U g)]
  have hd : mvfderiv (𝓡 n) (fun y ↦ evalCovTensor0 (riemannField g y)
      (fun r ↦ coordVec U (![a, b, c, d] r) y)) x (coordVec U e x) = 0 := by
    simp_rw [vec4_coordVec]
    by_cases h4 : a.1 / 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ a.1 / 2 = d.1 / 2
    · exact hR_deriv x a b c d e h4.1 h4.2.1 h4.2.2 fun h ↦ hblk ⟨h4.1, h4.2.1, h4.2.2, h.symm⟩
    · rw [show (fun y ↦ evalCovTensor0 (riemannField g y) ![coordVec U a y, coordVec U b y,
          coordVec U c y, coordVec U d y]) = fun _ ↦ 0 from funext fun y ↦ hR_block y a b c d h4,
        mvfderiv_const, _root_.zero_apply]
  have hsum (r : Fin 4) (m : Fin n) : Γ x e (![a, b, c, d] r) m * evalCovTensor0
      (riemannField g x) (fun j ↦ coordVec U (Function.update ![a, b, c, d] r m j) x) = 0 := by
    by_contra hne; obtain ⟨her, hem⟩ := hΓ_block x e (![a, b, c, d] r) m (left_ne_zero_of_mul hne)
    have hRne := right_ne_zero_of_mul hne
    fin_cases r <;> dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at her <;>
      simp only [fun_update_vec4] at hRne <;>
      obtain ⟨h1, h2, h3⟩ := riemann_nonzero_block g hR_block hRne
    · exact hblk ⟨her.symm.trans (hem.trans h1), her.symm.trans (hem.trans h2),
        her.symm.trans (hem.trans h3), her.symm⟩
    · exact hblk ⟨h1.trans (hem.symm.trans her), h2, h3, h1.trans hem.symm⟩
    · exact hblk ⟨h1, h2.trans (hem.symm.trans her), h3, h2.trans hem.symm⟩
    · exact hblk ⟨h1, h2, h3.trans (hem.symm.trans her), h3.trans hem.symm⟩
  rw [hd]; simp only [hsum, Finset.sum_const_zero, sub_zero]

theorem covDeriv_diag_two_form
    (g : ContMDiffNondegenerateMetric (I := 𝓡 n) (M := U)) {Γ} (hΓ : IsCoordChristoffel g Γ)
    {T : TensorField0 (𝓡 n) U 2} (hT : IsSmoothTensorField0 T) (σ : U → Fin n → ℝ)
    (hT_diag : ∀ (y : U) (p q : Fin n),
      evalCovTensor0 (T y) ![coordVec U p y, coordVec U q y] = if p = q then σ y p else 0)
    (x : U) (a b c : Fin n) : evalCovTensor0 (covDerivField g T x) ![coordVec U a x,
      coordVec U b x, coordVec U c x] = (if a = b then mvfderiv (𝓡 n) (fun y ↦ σ y a) x
        (coordVec U c x) else 0) - (Γ x c a b * σ x b + Γ x c b a * σ x a) := by
  have hsnoc : ![coordVec U a x, coordVec U b x, coordVec U c x] =
      Fin.snoc (fun r ↦ coordVec U (![a, b] r) x) (coordVec U c x) := by
    ext r; fin_cases r <;> rfl
  rw [hsnoc, covDeriv_coordVec_of_christoffel U g Γ hΓ hT]
  simp_rw [show ∀ y : U, (fun r ↦ coordVec U (![a, b] r) y) = ![coordVec U a y, coordVec U b y]
    from fun y ↦ by ext r; fin_cases r <;> rfl, hT_diag]
  rw [Fin.sum_univ_two]; simp only [Fin.isValue, fun_update_vec2, hT_diag]
  have h0 : (∑ m : Fin n, Γ x c (![a, b] 0) m * (if m = b then σ x m else 0)) =
      Γ x c a b * σ x b := by
    rw [Finset.sum_eq_single b (fun m _ hm ↦ by simp [hm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have h1 : (∑ m : Fin n, Γ x c (![a, b] 1) m * (if a = m then σ x a else 0)) =
      Γ x c b a * σ x a := by
    rw [Finset.sum_eq_single a (fun m _ hm ↦ by simp [hm.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [h0, h1]; by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
  · simp only [hab, ↓reduceIte, mvfderiv_const, _root_.zero_apply]

/-- Christoffel symbol array for a `2 × 2` coordinate-swapped diagonal metric block. -/
def swapProdG (p q : Fin n) (x : U) (i j m : Fin n) : ℝ :=
  if m = p then if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (2 * x.1 q)⁻¹
    else if i = q ∧ j = q then -(2 * x.1 q)⁻¹ else 0
  else if m = q then if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (2 * x.1 p)⁻¹
    else if i = p ∧ j = p then -(2 * x.1 p)⁻¹ else 0 else 0

theorem swapProdG_def (p q : Fin n) (x : U) (i j m : Fin n) : swapProdG p q x i j m =
    if m = p then if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (2 * x.1 q)⁻¹
      else if i = q ∧ j = q then -(2 * x.1 q)⁻¹ else 0
    else if m = q then if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (2 * x.1 p)⁻¹
      else if i = p ∧ j = p then -(2 * x.1 p)⁻¹ else 0 else 0 := by rfl

theorem contMDiff_swapProdG (p q : Fin n) (hp_nz : ∀ y : U, y.1 p ≠ 0)
    (hq_nz : ∀ y : U, y.1 q ≠ 0) (i j m : Fin n) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ swapProdG p q y i j m) := by
  have hi (k : Fin n) (hk : ∀ y : U, y.1 k ≠ 0) :
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ (2 * y.1 k)⁻¹) := by
    simpa only [pow_one] using contMDiff_inv_const_mul_pow 2 1 k hk (by norm_num)
  dsimp only [swapProdG]; split_ifs; exacts [hi q hq_nz, (hi q hq_nz).neg, contMDiff_const,
    hi p hp_nz, (hi p hp_nz).neg, contMDiff_const, contMDiff_const]

theorem mvfderiv_swapProdG_off (p q : Fin n) (hp_nz : ∀ y : U, y.1 p ≠ 0)
    (hq_nz : ∀ y : U, y.1 q ≠ 0) (x : U) {t : Fin n} (htp : t ≠ p) (htq : t ≠ q)
    (i j m : Fin n) : mvfderiv (𝓡 n) (fun y ↦ swapProdG p q y i j m) x (coordVec U t x) = 0 := by
  have hd (k : Fin n) (hk : ∀ y : U, y.1 k ≠ 0) (htk : t ≠ k) :
      mvfderiv (𝓡 n) (fun y ↦ (2 * y.1 k)⁻¹) x (coordVec U t x) = 0 := by
    simpa [pow_one, htk] using
      mvfderiv_inv_const_mul_pow_coordVec 2 (by norm_num) 1 (by norm_num) k t (hk x)
  have hdn (k : Fin n) (hk : ∀ y : U, y.1 k ≠ 0) (htk : t ≠ k) :
      mvfderiv (𝓡 n) (fun y ↦ -(2 * y.1 k)⁻¹) x (coordVec U t x) = 0 := by
    rw [show (fun y : U ↦ -(2 * y.1 k)⁻¹) = -(fun y ↦ (2 * y.1 k)⁻¹) from rfl,
      mvfderiv_neg, _root_.neg_apply, hd k hk htk, neg_zero]
  dsimp only [swapProdG]; split_ifs <;>
    (first | exact hd q hq_nz htq | exact hdn q hq_nz htq |
      exact hd p hp_nz htp | exact hdn p hp_nz htp | (rw [mvfderiv_const, _root_.zero_apply]))

theorem diagChristoffel_swapProdG (w : Fin n → U → ℝ) {p q : Fin n} (hpq : p ≠ q)
    (hwp : w p = fun y ↦ y.1 q) (hwq : w q = fun y ↦ y.1 p) (x : U) {i j m : Fin n}
    (hi : i = p ∨ i = q) (hj : j = p ∨ j = q) (hm : m = p ∨ m = q) :
    diagChristoffel U w x i j m = swapProdG p q x i j m := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hm with rfl | rfl <;>
    (simp only [diagChristoffel_def, swapProdG, hwp, hwq, mvfderiv_coord_coordVec];
      first | (simp [hpq, hpq.symm]; done) | (simp [hpq, hpq.symm]; ring))

/-- Christoffel symbol array for a `2 × 2` hyperbolic-half-plane diagonal metric block. -/
def hypG (p q : Fin n) (x : U) (i j m : Fin n) : ℝ :=
  if m = p then
    if (i = p ∧ j = p) ∨ (i = q ∧ j = q) then if i = p then -(x.1 p)⁻¹ else (x.1 p)⁻¹ else 0
  else if m = q then if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then -(x.1 p)⁻¹ else 0 else 0

theorem hypG_def (p q : Fin n) (x : U) (i j m : Fin n) : hypG p q x i j m =
    if m = p then
      if (i = p ∧ j = p) ∨ (i = q ∧ j = q) then if i = p then -(x.1 p)⁻¹ else (x.1 p)⁻¹ else 0
    else if m = q then if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then -(x.1 p)⁻¹ else 0 else 0 := by rfl

theorem contMDiff_hypG (p q : Fin n) (hp_nz : ∀ y : U, y.1 p ≠ 0) (i j m : Fin n) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ hypG p q y i j m) := by
  have hi : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ (y.1 p)⁻¹) := by
    simpa only [one_mul, pow_one] using contMDiff_inv_const_mul_pow 1 1 p hp_nz (by norm_num)
  dsimp only [hypG]; split_ifs
  exacts [hi.neg, hi, contMDiff_const, hi.neg, contMDiff_const, contMDiff_const]

theorem mvfderiv_hypG_off (p q : Fin n) (hp_nz : ∀ y : U, y.1 p ≠ 0) (x : U)
    {t : Fin n} (htp : t ≠ p) (i j m : Fin n) :
    mvfderiv (𝓡 n) (fun y ↦ hypG p q y i j m) x (coordVec U t x) = 0 := by
  have hd : mvfderiv (𝓡 n) (fun y ↦ (y.1 p)⁻¹) x (coordVec U t x) = 0 := by
    simpa [one_mul, pow_one, htp] using
      mvfderiv_inv_const_mul_pow_coordVec 1 (by norm_num) 1 (by norm_num) p t (hp_nz x)
  have hdn : mvfderiv (𝓡 n) (fun y ↦ -(y.1 p)⁻¹) x (coordVec U t x) = 0 := by
    rw [show (fun y : U ↦ -(y.1 p)⁻¹) = -(fun y ↦ (y.1 p)⁻¹) from rfl,
      mvfderiv_neg, _root_.neg_apply, hd, neg_zero]
  dsimp only [hypG]; split_ifs <;>
    first | exact hd | exact hdn | (rw [mvfderiv_const, _root_.zero_apply])

theorem diagChristoffel_hypG (w : Fin n → U → ℝ) {p q : Fin n} (hpq : p ≠ q)
    (hp_nz : ∀ y : U, y.1 p ≠ 0) (hwp : w p = fun y ↦ (y.1 p ^ 2)⁻¹)
    (hwq : w q = fun y ↦ (y.1 p ^ 2)⁻¹) (x : U) {i j m : Fin n} (hi : i = p ∨ i = q)
    (hj : j = p ∨ j = q) (hm : m = p ∨ m = q) :
    diagChristoffel U w x i j m = hypG p q x i j m := by
  have hd (r : Fin n) : mvfderiv (𝓡 n) (fun y ↦ (y.1 p ^ 2)⁻¹) x (coordVec U r x) =
      if r = p then -(2 / x.1 p ^ 3) else 0 := by
    simpa only [one_mul, Nat.cast_ofNat] using
      mvfderiv_inv_const_mul_pow_coordVec 1 (by norm_num) 2 (by norm_num) p r (hp_nz x)
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hm with hm | hm <;>
    (simp only [hi, hj, hm, diagChristoffel_def, hypG, hwp, hwq, hd];
      first | (simp [hpq, hpq.symm]; done) | (simp [hpq, hpq.symm]; field_simp [hp_nz x]))

end BlockDiag

end

end Papers.arxiv_1504_02535
