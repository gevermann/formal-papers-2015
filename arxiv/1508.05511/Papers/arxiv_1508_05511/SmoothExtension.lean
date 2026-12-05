module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, Dorin Popescu, "A method to
   compute the General Neron Desingularization in the frame of one dimensional local domains",
   arXiv:1508.05511, https://arxiv.org/abs/1508.05511. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_1508_05511.Defs
public import Papers.arxiv_1508_05511.JacobianTaylor

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

/-!
# The Scaled-Taylor Smooth Extension `E_{s s' s''}`

Formalizes the scaled-Taylor smooth extension `E_{s s' s''}` shared by Section 3
(Theorem 3, `main.tex:530-555`) and Section 4 (Theorem 20, `main.tex:568-578`)
of `arXiv:1508.05511` (`v1`) over an arbitrary commutative ring `D`.

## Main declarations

* `Papers.arxiv_1508_05511.scaledTaylorDegree`, `Papers.arxiv_1508_05511.scaledTaylorH`,
  `Papers.arxiv_1508_05511.scaledTaylorG`, `Papers.arxiv_1508_05511.scaledTaylor_f_sub_g_mem_h`
* `Papers.arxiv_1508_05511.scaledTaylorSPrime`,
  `Papers.arxiv_1508_05511.scaledTaylorSDoublePrime`
* `Papers.arxiv_1508_05511.scaledTaylorHG`, `Papers.arxiv_1508_05511.scaledTaylorIdeal`,
  `Papers.arxiv_1508_05511.scaledTaylorQuot`, `Papers.arxiv_1508_05511.scaledTaylorLocEl`,
  `Papers.arxiv_1508_05511.scaledTaylorIncl`
* `Papers.arxiv_1508_05511.isStandardSmooth_away_scaledTaylorQuot`,
  `Papers.arxiv_1508_05511.eval_scaledTaylorG_eq_zero_of_mul_sq`,
  `Papers.arxiv_1508_05511.scaledTaylorLift`

## Source correspondence

* Section 3 (`main.tex:530-555`), Section 4 (`main.tex:568-578`).

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_1508_05511

open MvPolynomial

section PrivateHelpers

private lemma pderiv_mem_of_mem_sq {R : Type*} [CommRing R] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) R)) (k : Fin n) {q : MvPolynomial (Fin n) R}
    (hq : q ∈ J ^ 2) : pderiv k q ∈ J := by
  rw [pow_two] at hq
  refine Submodule.mul_induction_on hq (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [pderiv_mul]; exact J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_right _ ha)
  · rw [map_add]; exact J.add_mem hx hy

private lemma prod_pow_mem_ideal_pow {R ι : Type*} [CommRing R] (J : Ideal R)
    (s : Finset ι) (g : ι → R) (hg : ∀ k ∈ s, g k ∈ J) (e : ι → ℕ) :
    (∏ k ∈ s, g k ^ e k) ∈ J ^ (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.sum_insert hks, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg k (Finset.mem_insert_self k s)) _)
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

private lemma prod_sub_prod_mem_ideal {R ι : Type*} [CommRing R] (J : Ideal R)
    (s : Finset ι) (f g : ι → R) (h : ∀ x ∈ s, f x - g x ∈ J) :
    (∏ x ∈ s, f x) - ∏ x ∈ s, g x ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs, show f x * (∏ y ∈ s, f y) -
      g x * (∏ y ∈ s, g y) = (f x - g x) * (∏ y ∈ s, f y) +
        g x * ((∏ y ∈ s, f y) - ∏ y ∈ s, g y) by ring]
    exact J.add_mem (J.mul_mem_right _ (h x (Finset.mem_insert_self x s)))
      (J.mul_mem_left _ (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy)))

private lemma rename_inl_eq_aeval_taylor {D : Type*} [CommRing D] {n : ℕ}
    (y' : Fin n → D) (F : MvPolynomial (Fin n) D) :
    rename Sum.inl F =
      aeval (fun k ↦ X (Sum.inl k) - C (y' k) : Fin n → MvPolynomial (Fin n ⊕ Fin n) D)
        (taylor y' F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, taylor_X, map_add, aeval_X, aeval_C, algebraMap_eq]
    rw [hp]; ring

private lemma pderiv_rename_compl {D : Type*} [CommRing D] {α β : Type*}
    {f : α → β} {p : MvPolynomial α D} {b : β} (hb : b ∉ Set.range f) :
    pderiv b (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (vars_rename f p hmem)
  exact hb ⟨a, ha⟩

private lemma quotient_away_equiv {D : Type u} [CommRing D] {τ : Type*}
    (J : Ideal (MvPolynomial τ D)) (t₀ : MvPolynomial τ D) :
    let I_loc : Ideal (MvPolynomial (τ ⊕ Unit) D) :=
      Ideal.map (rename Sum.inl) J ⊔ Ideal.span {X (Sum.inr ()) * rename Sum.inl t₀ - 1}
    ∃ e : (MvPolynomial (τ ⊕ Unit) D ⧸ I_loc) ≃ₐ[D] Localization.Away (Ideal.Quotient.mk J t₀),
      ∀ p, e (Ideal.Quotient.mk I_loc (rename Sum.inl p)) =
        algebraMap (MvPolynomial τ D ⧸ J) _ (Ideal.Quotient.mk J p) := by
  classical
  intro I_loc
  let B := MvPolynomial τ D ⧸ J
  let B_loc := Localization.Away (Ideal.Quotient.mk J t₀)
  let Q_loc := MvPolynomial (τ ⊕ Unit) D ⧸ I_loc
  let Φ₀ : MvPolynomial (τ ⊕ Unit) D →ₐ[D] B_loc :=
    aeval (Sum.elim (fun j ↦ algebraMap B B_loc (Ideal.Quotient.mk J (X j)))
      (fun _ ↦ IsLocalization.Away.invSelf (Ideal.Quotient.mk J t₀)))
  have hΦ₀_inl : ∀ p : MvPolynomial τ D,
      Φ₀ (rename Sum.inl p) = algebraMap B B_loc (Ideal.Quotient.mk J p) := fun p ↦ by
    have hinj : Φ₀.comp (rename Sum.inl) =
        (IsScalarTower.toAlgHom D B B_loc).comp (Ideal.Quotient.mkₐ D J) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      change Φ₀ (rename Sum.inl (X j)) = algebraMap B B_loc (Ideal.Quotient.mk J (X j))
      simp [Φ₀]
    exact AlgHom.congr_fun hinj p
  have hΦ₀_ker : I_loc ≤ RingHom.ker Φ₀ := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · change Φ₀ (rename Sum.inl p) = 0
      rw [hΦ₀_inl, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    · change Φ₀ (X (Sum.inr ()) * rename Sum.inl t₀ - 1) = 0
      rw [map_sub, map_mul, aeval_X, hΦ₀_inl, Sum.elim_inr, mul_comm,
        IsLocalization.Away.mul_invSelf, map_one, sub_self]
  let Φ : Q_loc →ₐ[D] B_loc := Ideal.Quotient.liftₐ I_loc Φ₀ hΦ₀_ker
  let ψ₀ : B →ₐ[D] Q_loc :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ D I_loc).comp (rename Sum.inl)) fun p hp ↦ by
      change Ideal.Quotient.mk I_loc (rename Sum.inl p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))
  have hZ_eq : Ideal.Quotient.mk I_loc (X (Sum.inr ())) * ψ₀ (Ideal.Quotient.mk J t₀) = 1 := by
    change Ideal.Quotient.mk I_loc (X (Sum.inr ())) *
      Ideal.Quotient.mk I_loc (rename Sum.inl t₀) = 1
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I_loc), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hu : IsUnit (ψ₀ (Ideal.Quotient.mk J t₀)) :=
    ⟨⟨ψ₀ (Ideal.Quotient.mk J t₀), Ideal.Quotient.mk I_loc (X (Sum.inr ())),
      (mul_comm (ψ₀ (Ideal.Quotient.mk J t₀)) (Ideal.Quotient.mk I_loc (X (Sum.inr ())))).trans
        hZ_eq, hZ_eq⟩, rfl⟩
  let Ψ : B_loc →ₐ[D] Q_loc := IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk J t₀) hu
  have hΦΨ : Φ.comp Ψ = AlgHom.id D B_loc := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers (Ideal.Quotient.mk J t₀))
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun q ↦ ?_
    change Φ (Ψ (algebraMap B B_loc (Ideal.Quotient.mk J q))) =
      algebraMap B B_loc (Ideal.Quotient.mk J q)
    rw [show Ψ (algebraMap B B_loc (Ideal.Quotient.mk J q)) = ψ₀ (Ideal.Quotient.mk J q) by
      dsimp only [Ψ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl]
    exact hΦ₀_inl q
  have hΨΦ : Ψ.comp Φ = AlgHom.id D Q_loc := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) ?_
    · change (Ψ.comp Φ) (algebraMap D Q_loc a) = algebraMap D Q_loc a
      exact (Ψ.comp Φ).commutes a
    · rintro (j | ⟨⟨⟩⟩)
      · change Ψ (Φ (Ideal.Quotient.mk I_loc (X (Sum.inl j)))) =
          Ideal.Quotient.mk I_loc (X (Sum.inl j))
        rw [← rename_X Sum.inl j, show Φ (Ideal.Quotient.mk I_loc (rename Sum.inl (X j))) =
          Φ₀ (rename Sum.inl (X j)) from rfl, hΦ₀_inl (X j)]
        dsimp only [Ψ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
      · have hΦZ : Φ (Ideal.Quotient.mk I_loc (X (Sum.inr ()))) =
            IsLocalization.Away.invSelf (Ideal.Quotient.mk J t₀) := by
          change Φ₀ (X (Sum.inr ())) = _; simp [Φ₀]
        change Ψ (Φ (Ideal.Quotient.mk I_loc (X (Sum.inr ())))) =
          Ideal.Quotient.mk I_loc (X (Sum.inr ()))
        rw [hΦZ]
        apply hu.mul_left_cancel
        have h1 : ψ₀ (Ideal.Quotient.mk J t₀) =
            Ψ (algebraMap B B_loc (Ideal.Quotient.mk J t₀)) :=
          (IsLocalization.Away.lift_eq (Ideal.Quotient.mk J t₀) hu _).symm
        rw [h1, ← map_mul, mul_comm, mul_comm (IsLocalization.Away.invSelf _),
          IsLocalization.Away.mul_invSelf, map_one, ← h1, mul_comm, hZ_eq]
  exact ⟨AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ, fun p ↦ hΦ₀_inl p⟩

end PrivateHelpers

section ScaledTaylorBuildingBlocks

/-- Scaled Taylor degree bound `p = max 1 (sup_i deg f_i)` (`main.tex:547`). -/
noncomputable def scaledTaylorDegree {D : Type u} [CommRing D] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) D) : ℕ :=
  max 1 (Finset.univ.sup fun i ↦ (f i).totalDegree)

/-- Definitional equality for `scaledTaylorDegree`. -/
theorem scaledTaylorDegree_def {D : Type u} [CommRing D] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) D) :
    scaledTaylorDegree f = max 1 (Finset.univ.sup fun i ↦ (f i).totalDegree) := by
  unfold scaledTaylorDegree; rfl

/-- `1 ≤ scaledTaylorDegree f`. -/
theorem one_le_scaledTaylorDegree {D : Type u} [CommRing D] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) D) :
    1 ≤ scaledTaylorDegree f := by
  rw [scaledTaylorDegree_def]; exact le_max_left _ _

/-- Every polynomial in `f` has total degree at most `scaledTaylorDegree f`. -/
theorem totalDegree_le_scaledTaylorDegree {D : Type u} [CommRing D] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) D) (i : Fin r) :
    (f i).totalDegree ≤ scaledTaylorDegree f := by
  rw [scaledTaylorDegree_def]
  exact (Finset.le_sup (f := fun j ↦ (f j).totalDegree) (Finset.mem_univ i)).trans
    (le_max_right _ _)

/-- Linear change-of-variables relation `h_k = s(Y_k - y'_k) - d (G₀ T)_k` in `D[Y, T]`
(`main.tex:541`, `571`). -/
noncomputable def scaledTaylorH {D : Type u} [CommRing D] {n : ℕ}
    (s d : D) (y' : Fin n → D) (G₀ : Matrix (Fin n) (Fin n) D) (k : Fin n) :
    MvPolynomial (Fin n ⊕ Fin n) D :=
  C s * (X (Sum.inl k) - C (y' k)) - C d * ∑ j : Fin n, C (G₀ k j) * X (Sum.inr j)

/-- Definitional equality for `scaledTaylorH`. -/
theorem scaledTaylorH_def {D : Type u} [CommRing D] {n : ℕ}
    (s d : D) (y' : Fin n → D) (G₀ : Matrix (Fin n) (Fin n) D) (k : Fin n) :
    scaledTaylorH s d y' G₀ k =
      C s * (X (Sum.inl k) - C (y' k)) - C d * ∑ j : Fin n, C (G₀ k j) * X (Sum.inr j) := by
  unfold scaledTaylorH; rfl

/-- Evaluating `scaledTaylorH` under `Sum.elim y_target t_target`. -/
@[simp]
theorem aeval_sumElim_scaledTaylorH {D : Type u} {R : Type v} [CommRing D] [CommRing R]
    [Algebra D R] {n : ℕ} (s d : D) (y' : Fin n → D) (G₀ : Matrix (Fin n) (Fin n) D)
    (y_target t_target : Fin n → R) (k : Fin n) :
    aeval (Sum.elim y_target t_target) (scaledTaylorH s d y' G₀ k) =
      algebraMap D R s * (y_target k - algebraMap D R (y' k)) -
        algebraMap D R d * ∑ j : Fin n, algebraMap D R (G₀ k j) * t_target j := by
  simp [scaledTaylorH_def]

end ScaledTaylorBuildingBlocks

section ScaledTaylorSetup

variable {D : Type u} [CommRing D] {n r : ℕ} {I : Ideal (MvPolynomial (Fin n) D)}
  (f : Fin r → I) (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) D) (s d : D) (y' : Fin n → D)

/-- Scaled evaluation `s''₀` satisfying `P(y' + s⁻¹ d G₀ T) = d s''₀` and
`s''₀ ≡ s^(deg P + 1) mod (T)` (`main.tex:552`). -/
noncomputable def scaledTaylorSDoublePrime : MvPolynomial (Fin n) D :=
  let P := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  C (s ^ (P.totalDegree + 1)) +
    ∑ α ∈ (taylor y' P).support with 1 ≤ α.sum (fun _ m ↦ m),
      C ((taylor y' P).coeff α * s ^ (P.totalDegree - α.sum (fun _ m ↦ m)) *
        d ^ (α.sum (fun _ m ↦ m) - 1)) *
        ∏ k : Fin n, (∑ j : Fin n, C (G₀ k j) * X j) ^ α k

/-- Definitional equality for `scaledTaylorSDoublePrime`. -/
theorem scaledTaylorSDoublePrime_def :
    let P := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N
    let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
    scaledTaylorSDoublePrime f σ N s d y' =
      C (s ^ (P.totalDegree + 1)) +
        ∑ α ∈ (taylor y' P).support with 1 ≤ α.sum (fun _ m ↦ m),
          C ((taylor y' P).coeff α * s ^ (P.totalDegree - α.sum (fun _ m ↦ m)) *
            d ^ (α.sum (fun _ m ↦ m) - 1)) *
            ∏ k : Fin n, (∑ j : Fin n, C (G₀ k j) * X j) ^ α k := by
  unfold scaledTaylorSDoublePrime; rfl

/-- `s''₀ ≡ s^(deg P + 1) mod (T)` (`main.tex:552`). -/
theorem scaledTaylorSDoublePrime_sub_mem :
    let P := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N
    scaledTaylorSDoublePrime f σ N s d y' - C (s ^ (P.totalDegree + 1)) ∈
      Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) D)) := by
  classical
  let J : Ideal (MvPolynomial (Fin n) D) := Ideal.span (Set.range X)
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  rw [scaledTaylorSDoublePrime_def]; dsimp only; rw [add_sub_cancel_left]
  refine Ideal.sum_mem _ fun α hα ↦ Ideal.mul_mem_left _ _ ?_
  have hlin : ∀ k ∈ (Finset.univ : Finset (Fin n)), (∑ j : Fin n, C (G₀ k j) * X j) ∈ J :=
    fun k _ ↦ Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hmem := prod_pow_mem_ideal_pow J Finset.univ (fun k ↦ ∑ j : Fin n, C (G₀ k j) * X j) hlin α
  rw [show ∑ k : Fin n, α k = α.sum (fun _ m ↦ m) by simp [Finsupp.sum_fintype]] at hmem
  simpa only [pow_one] using Ideal.pow_le_pow_right (Finset.mem_filter.mp hα).2 hmem

/-- Congruence `s^(deg P) P(Y) - d s''₀(T) ∈ (h)` (`main.tex:552`). -/
theorem scaledTaylor_P_sub_sDoublePrime_mem
    (hP_eval : eval y' (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N) =
      d * s) :
    let P := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N
    let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
    C (s ^ P.totalDegree) * rename Sum.inl P -
        C d * rename Sum.inr (scaledTaylorSDoublePrime f σ N s d y') ∈
      Ideal.span (Set.range (scaledTaylorH s d y' G₀)) := by
  classical
  dsimp only
  let P := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N
  let dP := P.totalDegree
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  let I_h := Ideal.span (Set.range (scaledTaylorH s d y' G₀))
  let L : Fin n → MvPolynomial (Fin n ⊕ Fin n) D := fun k ↦ C s * (X (Sum.inl k) - C (y' k))
  let R : Fin n → MvPolynomial (Fin n ⊕ Fin n) D :=
    fun k ↦ C d * ∑ j : Fin n, C (G₀ k j) * X (Sum.inr j)
  have hprod_cong : ∀ α : Fin n →₀ ℕ,
      (∏ k : Fin n, L k ^ α k) - ∏ k : Fin n, R k ^ α k ∈ I_h := by
    refine fun α ↦ prod_sub_prod_mem_ideal I_h Finset.univ _ _ fun k _ ↦ ?_
    induction α k with
    | zero => simp
    | succ m ih =>
      rw [show L k ^ (m + 1) - R k ^ (m + 1) =
        (L k - R k) * L k ^ m + R k * (L k ^ m - R k ^ m) by ring]
      exact I_h.add_mem (I_h.mul_mem_right _ (Ideal.subset_span ⟨k, rfl⟩)) (I_h.mul_mem_left _ ih)
  have hP_exp : C (s ^ dP) * rename Sum.inl P =
      ∑ α ∈ (taylor y' P).support,
        C ((taylor y' P).coeff α * s ^ (dP - α.sum (fun _ m ↦ m))) * ∏ k : Fin n, L k ^ α k := by
    rw [rename_inl_eq_aeval_taylor y' P]
    conv_lhs => rhs; rw [(taylor y' P).as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hdeg_le : α.sum (fun _ m ↦ m) ≤ dP :=
      le_trans (Finset.le_sup (f := fun β : Fin n →₀ ℕ ↦ β.sum fun _ m ↦ m) hα)
        (totalDegree_taylor_le y' P)
    have hprod_aeval : aeval (fun k ↦ X (Sum.inl k) - C (y' k) :
        Fin n → MvPolynomial (Fin n ⊕ Fin n) D) (monomial α ((taylor y' P).coeff α)) =
        C ((taylor y' P).coeff α) * ∏ k : Fin n, (X (Sum.inl k) - C (y' k)) ^ α k := by
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, map_finsuppProd, Finsupp.prod,
        ← Finset.prod_subset (Finset.subset_univ α.support)
          (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])]
      simp
    have hsp : s ^ dP = s ^ (dP - α.sum (fun _ m ↦ m)) * ∏ k : Fin n, s ^ α k := by
      rw [Finset.prod_pow_eq_pow_sum, show ∑ k : Fin n, α k = α.sum (fun _ m ↦ m) by
        simp [Finsupp.sum_fintype], ← pow_add, Nat.sub_add_cancel hdeg_le]
    rw [hprod_aeval, hsp]
    simp only [map_mul, L, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]; ring
  let T_term : (Fin n →₀ ℕ) → MvPolynomial (Fin n ⊕ Fin n) D := fun α ↦
    C ((taylor y' P).coeff α * s ^ (dP - α.sum (fun _ m ↦ m))) * ∏ k : Fin n, R k ^ α k
  have hRHS_exp : ∑ α ∈ (taylor y' P).support, T_term α =
      C d * rename Sum.inr (scaledTaylorSDoublePrime f σ N s d y') := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (taylor y' P).support)
      (p := fun α ↦ α.sum (fun _ m ↦ m) = 0)]
    have hsum0 : ∀ α : Fin n →₀ ℕ, α.sum (fun _ m ↦ m) = 0 ↔ α = 0 := fun α ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.sum_eq_zero_iff]
      exact ⟨fun h ↦ Finsupp.ext fun k ↦ h k (Finset.mem_univ k), fun h _ _ ↦ by simp [h]⟩
    have h0 : ∑ α ∈ (taylor y' P).support with α.sum (fun _ m ↦ m) = 0, T_term α =
        C d * C (s ^ (dP + 1)) := by
      have heq : (taylor y' P).support.filter (fun α ↦ α.sum (fun _ m ↦ m) = 0) =
          (taylor y' P).support.filter (· = 0) := by
        ext α; simp [hsum0]
      rw [heq, Finset.filter_eq']
      split_ifs with h0
      · simp only [Finset.sum_singleton, T_term, Finsupp.sum_zero_index, tsub_zero,
          Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
          ← constantCoeff_eq, constantCoeff_taylor, pow_succ, ← map_mul]
        rw [show eval y' P = d * s from hP_eval]; congr 1; ring
      · have hzero : eval y' P = 0 := by
          rw [← constantCoeff_taylor, constantCoeff_eq]; exact notMem_support_iff.mp h0
        simp only [Finset.sum_empty, ← map_mul, pow_succ]
        rw [show d * (s ^ dP * s) = (d * s) * s ^ dP by ring, ← hP_eval, hzero, zero_mul, map_zero]
    have hge : (taylor y' P).support.filter (fun α ↦ ¬ α.sum (fun _ m ↦ m) = 0) =
        (taylor y' P).support.filter (fun α ↦ 1 ≤ α.sum (fun _ m ↦ m)) := by
      ext α; simp [Nat.one_le_iff_ne_zero]
    have h1 : ∑ α ∈ (taylor y' P).support with 1 ≤ α.sum (fun _ m ↦ m), T_term α =
        C d * rename Sum.inr (∑ α ∈ (taylor y' P).support with 1 ≤ α.sum (fun _ m ↦ m),
          C ((taylor y' P).coeff α * s ^ (dP - α.sum (fun _ m ↦ m)) *
            d ^ (α.sum (fun _ m ↦ m) - 1)) *
            ∏ k : Fin n, (∑ j : Fin n, C (G₀ k j) * X j) ^ α k) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hd_pow : d ^ α.sum (fun _ m ↦ m) = d * d ^ (α.sum (fun _ m ↦ m) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_filter.mp hα).2]
      have hR_split : ∏ k : Fin n, R k ^ α k =
          C (d ^ α.sum (fun _ m ↦ m)) *
            rename Sum.inr (∏ k : Fin n, (∑ j : Fin n, C (G₀ k j) * X j) ^ α k) := by
        simp_rw [R, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
        rw [Finset.prod_pow_eq_pow_sum, show ∑ k : Fin n, α k = α.sum (fun _ m ↦ m) by
          simp [Finsupp.sum_fintype], map_prod]
        congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp [map_pow, map_sum, map_mul]
      simp only [T_term, hR_split, hd_pow, map_mul, rename_C]; ring
    rw [h0, hge, h1, scaledTaylorSDoublePrime_def, map_add, mul_add, rename_C]
  rw [hP_exp, ← hRHS_exp, ← Finset.sum_sub_distrib]
  exact I_h.sum_mem fun α _ ↦ by rw [← mul_sub]; exact I_h.mul_mem_left _ (hprod_cong α)

variable (b : Fin r → D)

/-- Scaled equation `g_i(T) = s^p b_i + s^p T_{σ i} + Q_i(T)` in `D[T]` (`main.tex:550`, `575`). -/
noncomputable def scaledTaylorG (i : Fin r) : MvPolynomial (Fin n) D :=
  let p := scaledTaylorDegree (fun j ↦ (f j).1)
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  C (s ^ p * b i) + C (s ^ p) * X (σ i) + taylorScaledQuadRemainder s d y' G₀ p (f i).1

/-- Definitional equality for `scaledTaylorG`. -/
theorem scaledTaylorG_def (i : Fin r) :
    scaledTaylorG f σ N s d y' b i =
      C (s ^ scaledTaylorDegree (fun j ↦ (f j).1) * b i) +
        C (s ^ scaledTaylorDegree (fun j ↦ (f j).1)) * X (σ i) +
        taylorScaledQuadRemainder s d y'
          ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y'))
          (scaledTaylorDegree (fun j ↦ (f j).1)) (f i).1 := by
  unfold scaledTaylorG; rfl

/-- Congruence `s^p f_i(Y) - d^2 g_i(T) ∈ (h)` (`main.tex:548-550`). -/
theorem scaledTaylor_f_sub_g_mem_h
    (hP_eval : eval y' (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N) =
      d * s)
    (hb : ∀ i, eval y' (f i).1 = d ^ 2 * b i) (i : Fin r) :
    C (s ^ scaledTaylorDegree (fun j ↦ (f j).1)) * rename Sum.inl (f i).1 -
        C (d ^ 2) * rename Sum.inr (scaledTaylorG f σ N s d y' b i) ∈
      Ideal.span (Set.range (scaledTaylorH s d y'
        ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')))) := by
  classical
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  have hcong := scaled_taylor_congruence s d y' G₀
    (totalDegree_le_scaledTaylorDegree (fun j ↦ (f j).1) i)
  have h_lin :
      (∑ k : Fin n, C (eval y' (pderiv k (f i).1)) *
        ∑ j : Fin n, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) D)) =
        C (d * s) * X (Sum.inr (σ i)) := by
    calc
      (∑ k : Fin n, C (eval y' (pderiv k (f i).1)) *
          ∑ j : Fin n, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) D))
          = ∑ j : Fin n, (∑ k : Fin n, C (eval y' (pderiv k (f i).1)) * C (G₀ k j)) *
              X (Sum.inr j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = ∑ j : Fin n, C (eval y' (if σ i = j then
            Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (σ b) (f a).1) * N else 0)) *
              X (Sum.inr j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
            rw [← sum_pderiv_mul_borderedJacobianAdj σ N (fun a ↦ (f a).1) i j, map_sum]
            simp [G₀, map_mul]
      _ = ∑ j : Fin n, (if σ i = j then C (d * s) * X (Sum.inr j) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hij
            · rw [hP_eval]
            · simp
      _ = C (d * s) * X (Sum.inr (σ i)) := by simp
  have hsp : s ^ (scaledTaylorDegree (fun j ↦ (f j).1) - 1) * s =
      s ^ scaledTaylorDegree (fun j ↦ (f j).1) := by
    rw [← pow_succ, Nat.sub_add_cancel (one_le_scaledTaylorDegree (fun j ↦ (f j).1))]
  have hrhs : C (s ^ scaledTaylorDegree (fun j ↦ (f j).1) * eval y' (f i).1) +
      (C (s ^ (scaledTaylorDegree (fun j ↦ (f j).1) - 1) * d) *
        (∑ k : Fin n, C (eval y' (pderiv k (f i).1)) *
          ∑ j : Fin n, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) D)) +
        C (d ^ 2) * rename Sum.inr (taylorScaledQuadRemainder s d y' G₀
          (scaledTaylorDegree (fun j ↦ (f j).1)) (f i).1)) =
      C (d ^ 2) * rename Sum.inr (scaledTaylorG f σ N s d y' b i) := by
    rw [h_lin, hb i, scaledTaylorG_def]
    rw [show C (s ^ (scaledTaylorDegree (fun j ↦ (f j).1) - 1) * d) *
        (C (d * s) * (X (Sum.inr (σ i)) : MvPolynomial (Fin n ⊕ Fin n) D)) =
        C (d ^ 2) * (C (s ^ scaledTaylorDegree (fun j ↦ (f j).1)) * X (Sum.inr (σ i))) by
      rw [← mul_assoc, ← map_mul, show (s ^ (scaledTaylorDegree (fun j ↦ (f j).1) - 1) * d) *
        (d * s) = d ^ 2 * (s ^ (scaledTaylorDegree (fun j ↦ (f j).1) - 1) * s) by ring, hsp,
        map_mul, mul_assoc]]
    simp only [map_add, map_mul, rename_C, rename_X, map_pow]; ring
  rw [show scaledTaylorH s d y' G₀ = fun k ↦ C s * (X (Sum.inl k) - C (y' k)) -
      C d * ∑ j : Fin n, C (G₀ k j) * X (Sum.inr j) from
    funext (scaledTaylorH_def s d y' G₀), ← hrhs]
  simpa only [sub_sub] using hcong

/-- `r × r` Jacobian minor `s'₀ = det (∂g_i / ∂T_{σ j})` in `D[T]` (`main.tex:552`). -/
noncomputable def scaledTaylorSPrime : MvPolynomial (Fin n) D :=
  Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (scaledTaylorG f σ N s d y' b i))

/-- Definitional equality for `scaledTaylorSPrime`. -/
theorem scaledTaylorSPrime_def :
    scaledTaylorSPrime f σ N s d y' b =
      Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (scaledTaylorG f σ N s d y' b i)) := by
  unfold scaledTaylorSPrime; rfl

/-- `s'₀ ≡ s^(rp) mod (T)` (`main.tex:552`). -/
theorem scaledTaylorSPrime_sub_mem :
    scaledTaylorSPrime f σ N s d y' b -
        C (s ^ (r * scaledTaylorDegree (fun j ↦ (f j).1))) ∈
      Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) D)) := by
  classical
  let J : Ideal (MvPolynomial (Fin n) D) := Ideal.span (Set.range X)
  let mkJ := Ideal.Quotient.mk J
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, scaledTaylorSPrime_def, RingHom.map_det mkJ]
  have hmat : mkJ.mapMatrix
      (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (scaledTaylorG f σ N s d y' b i)) =
      Matrix.diagonal (fun _ : Fin r ↦
        mkJ (C (s ^ scaledTaylorDegree (fun j ↦ (f j).1)))) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, scaledTaylorG_def,
      map_add, pderiv_C, zero_add, pderiv_C_mul, pderiv_X]
    have hQ : mkJ (pderiv (σ j) (taylorScaledQuadRemainder s d y' G₀
        (scaledTaylorDegree (fun j ↦ (f j).1)) (f i).1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (pderiv_mem_of_mem_sq J (σ j)
        (taylorScaledQuadRemainder_mem_sq s d y' G₀ _ (f i).1))
    rw [hQ, add_zero, map_mul]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_eq_same]
    · simp [hij]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin, ← map_pow, ← map_pow,
    ← pow_mul', sub_self]

/-- Ideal generated by `(h, g)` inside `D[Y, T]` (`main.tex:552`, `577`). -/
noncomputable def scaledTaylorHG : Ideal (MvPolynomial (Fin n ⊕ Fin n) D) :=
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  Ideal.span (Set.range (Sum.elim (scaledTaylorH s d y' G₀)
    (fun i ↦ rename Sum.inr (scaledTaylorG f σ N s d y' b i))))

/-- Definitional equality for `scaledTaylorHG`. -/
theorem scaledTaylorHG_def :
    scaledTaylorHG f σ N s d y' b =
      Ideal.span (Set.range (Sum.elim
        (scaledTaylorH s d y' ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')))
        (fun i ↦ rename Sum.inr (scaledTaylorG f σ N s d y' b i)))) := by
  unfold scaledTaylorHG; rfl

/-- Every `scaledTaylorH` generator belongs to `scaledTaylorHG`. -/
theorem scaledTaylorH_mem_scaledTaylorHG (k : Fin n) :
    scaledTaylorH s d y' ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')) k ∈
      scaledTaylorHG f σ N s d y' b := by
  rw [scaledTaylorHG_def]; exact Ideal.subset_span ⟨Sum.inl k, rfl⟩

/-- Every `rename Sum.inr (scaledTaylorG ... i)` belongs to `scaledTaylorHG`. -/
theorem rename_inr_scaledTaylorG_mem_scaledTaylorHG (i : Fin r) :
    rename Sum.inr (scaledTaylorG f σ N s d y' b i) ∈ scaledTaylorHG f σ N s d y' b := by
  rw [scaledTaylorHG_def]; exact Ideal.subset_span ⟨Sum.inr i, rfl⟩

/-- Defining ideal `(I, h, g)` of `E` in `D[Y, T]` (`main.tex:550`, `575`). -/
noncomputable def scaledTaylorIdeal : Ideal (MvPolynomial (Fin n ⊕ Fin n) D) :=
  Ideal.map (rename Sum.inl) I ⊔ scaledTaylorHG f σ N s d y' b

/-- Definitional equality for `scaledTaylorIdeal`. -/
theorem scaledTaylorIdeal_def :
    scaledTaylorIdeal f σ N s d y' b =
      Ideal.map (rename Sum.inl) I ⊔ scaledTaylorHG f σ N s d y' b := by
  unfold scaledTaylorIdeal; rfl

/-- Quotient algebra `E = D[Y, T] / (I, h, g)` (`main.tex:550`, `575`). -/
noncomputable abbrev scaledTaylorQuot : Type u :=
  MvPolynomial (Fin n ⊕ Fin n) D ⧸ scaledTaylorIdeal f σ N s d y' b

/-- Definitional equality for `scaledTaylorQuot`. -/
theorem scaledTaylorQuot_def :
    scaledTaylorQuot f σ N s d y' b =
      (MvPolynomial (Fin n ⊕ Fin n) D ⧸ scaledTaylorIdeal f σ N s d y' b) :=
  rfl

/-- Localization element `s * s' * s''` in `E` (`main.tex:552`, `577`). -/
noncomputable def scaledTaylorLocEl : scaledTaylorQuot f σ N s d y' b :=
  Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b)
    (C s * rename Sum.inr (scaledTaylorSPrime f σ N s d y' b) *
      rename Sum.inr (scaledTaylorSDoublePrime f σ N s d y'))

/-- Definitional equality for `scaledTaylorLocEl`. -/
theorem scaledTaylorLocEl_def :
    scaledTaylorLocEl f σ N s d y' b =
      Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b)
        (C s * rename Sum.inr (scaledTaylorSPrime f σ N s d y' b) *
          rename Sum.inr (scaledTaylorSDoublePrime f σ N s d y')) := by
  unfold scaledTaylorLocEl; rfl

/-- Canonical `D`-algebra morphism `D[Y] / I →ₐ[D] E_{s s' s''}` (`main.tex:550-552`). -/
noncomputable def scaledTaylorIncl :
    (MvPolynomial (Fin n) D ⧸ I) →ₐ[D]
      Localization.Away (scaledTaylorLocEl f σ N s d y' b) :=
  (IsScalarTower.toAlgHom D (scaledTaylorQuot f σ N s d y' b)
    (Localization.Away (scaledTaylorLocEl f σ N s d y' b))).comp
    (Ideal.Quotient.liftₐ I
      ((Ideal.Quotient.mkₐ D (scaledTaylorIdeal f σ N s d y' b)).comp
        (rename Sum.inl : MvPolynomial (Fin n) D →ₐ[D] MvPolynomial (Fin n ⊕ Fin n) D))
      fun p hp ↦ by
        change Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) (rename Sum.inl p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, scaledTaylorIdeal_def]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))

/-- Evaluation of `scaledTaylorIncl` on quotient classes. -/
@[simp]
theorem scaledTaylorIncl_mk (p : MvPolynomial (Fin n) D) :
    scaledTaylorIncl f σ N s d y' b (Ideal.Quotient.mk I p) =
      algebraMap (scaledTaylorQuot f σ N s d y' b)
        (Localization.Away (scaledTaylorLocEl f σ N s d y' b))
        (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) (rename Sum.inl p)) := by
  unfold scaledTaylorIncl; rfl

private lemma isStandardSmooth_localization_scaledTaylorHG :
    let J := scaledTaylorHG f σ N s d y' b
    let e_loc := Ideal.Quotient.mk J
      (C s * rename Sum.inr (scaledTaylorSPrime f σ N s d y' b))
    Algebra.IsStandardSmooth D (Localization.Away e_loc) := by
  classical
  intro J e_loc
  let U := Localization.Away e_loc
  let G₀ := (borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')
  let h := scaledTaylorH s d y' G₀
  let g := scaledTaylorG f σ N s d y' b
  let t₀ : MvPolynomial (Fin n ⊕ Fin n) D :=
    C s * rename Sum.inr (scaledTaylorSPrime f σ N s d y' b)
  let I_loc : Ideal (MvPolynomial ((Fin n ⊕ Fin n) ⊕ Unit) D) :=
    Ideal.map (rename Sum.inl) J ⊔ Ideal.span {X (Sum.inr ()) * rename Sum.inl t₀ - 1}
  obtain ⟨e_quot, he_quot⟩ := quotient_away_equiv J t₀
  let e_unit : Unit ≃ Fin 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun () ↦ rfl, fun x ↦ Fin.ext (by omega)⟩
  let e_fin : (Fin n ⊕ Fin n) ⊕ Unit ≃ Fin (n + n + 1) :=
    (Equiv.sumCongr finSumFinEquiv e_unit).trans finSumFinEquiv
  let e_rel : (Fin n ⊕ Fin r) ⊕ Unit ≃ Fin (n + r + 1) :=
    (Equiv.sumCongr finSumFinEquiv e_unit).trans finSumFinEquiv
  let e_mv := renameEquiv D e_fin
  let I' := I_loc.map e_mv.toRingHom
  let e_top : (MvPolynomial (Fin (n + n + 1)) D ⧸ I') ≃ₐ[D] U :=
    (Ideal.quotientEquivAlg I_loc I' e_mv rfl).symm.trans e_quot
  let rel₀ : (Fin n ⊕ Fin r) ⊕ Unit → MvPolynomial ((Fin n ⊕ Fin n) ⊕ Unit) D :=
    Sum.elim (Sum.elim (fun k ↦ rename Sum.inl (h k))
      (fun i ↦ rename Sum.inl (rename Sum.inr (g i))))
      (fun _ ↦ X (Sum.inr ()) * rename Sum.inl t₀ - 1)
  have hI_loc_eq : I_loc = Ideal.span (Set.range rel₀) := by
    refine le_antisymm (sup_le ?_ ?_) (Ideal.span_le.mpr ?_)
    · rw [Ideal.map_le_iff_le_comap]; dsimp only [J]
      rw [scaledTaylorHG_def, Ideal.span_le, Set.range_subset_iff]
      rintro (k | i)
      · exact Ideal.subset_span ⟨Sum.inl (Sum.inl k), rfl⟩
      · exact Ideal.subset_span ⟨Sum.inl (Sum.inr i), rfl⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.subset_span ⟨Sum.inr (), rfl⟩
    · rintro _ ⟨(k | i) | ⟨⟨⟩⟩, rfl⟩
      · exact Ideal.mem_sup_left
          (Ideal.mem_map_of_mem _ (scaledTaylorH_mem_scaledTaylorHG _ _ _ _ _ _ _ k))
      · exact Ideal.mem_sup_left
          (Ideal.mem_map_of_mem _ (rename_inr_scaledTaylorG_mem_scaledTaylorHG _ _ _ _ _ _ _ i))
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  let f' : Fin (n + r + 1) → I' := fun a ↦
    ⟨e_mv (rel₀ (e_rel.symm a)),
      Ideal.mem_map_of_mem _ (by rw [hI_loc_eq]; exact Ideal.subset_span ⟨_, rfl⟩)⟩
  let σ_base : (Fin n ⊕ Fin r) ⊕ Unit ↪ (Fin n ⊕ Fin n) ⊕ Unit :=
    ⟨Sum.map (Sum.map id σ) id, Function.Injective.sumMap
      (Function.Injective.sumMap Function.injective_id σ.injective) Function.injective_id⟩
  let σ' : Fin (n + r + 1) ↪ Fin (n + n + 1) :=
    e_rel.symm.toEmbedding.trans (σ_base.trans e_fin.toEmbedding)
  have hN' : (1 : MvPolynomial (Fin (n + n + 1)) D) ∈
      (Ideal.span (Set.range fun i ↦ (f' i).1)).colon I' := by
    rw [Submodule.mem_colon]; intro x hx; rw [smul_eq_mul, one_mul]
    obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective e_mv.toRingHom e_mv.surjective).mp hx
    rw [hI_loc_eq] at hq
    have hq_map : e_mv.toRingEquiv.toRingHom q ∈
        Ideal.map e_mv.toRingEquiv.toRingHom (Ideal.span (Set.range rel₀)) :=
      Ideal.mem_map_of_mem _ hq
    have himg : (e_mv.toRingHom '' Set.range rel₀) = Set.range (fun i ↦ (f' i).1) := by
      ext z; simp only [Set.mem_image, Set.mem_range, f']
      exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨e_rel a, by simp⟩,
        by rintro ⟨i, rfl⟩; exact ⟨rel₀ (e_rel.symm i), ⟨e_rel.symm i, rfl⟩, rfl⟩⟩
    rwa [Ideal.map_span, himg] at hq_map
  have hu' : IsUnit (Ideal.Quotient.mk I'
      (Matrix.det (Matrix.of fun i j : Fin (n + r + 1) ↦ pderiv (σ' j) (f' i).1) * 1)) := by
    let J₀ : Matrix ((Fin n ⊕ Fin r) ⊕ Unit) ((Fin n ⊕ Fin r) ⊕ Unit)
        (MvPolynomial ((Fin n ⊕ Fin n) ⊕ Unit) D) :=
      Matrix.of fun a b ↦ pderiv (σ_base b) (rel₀ a)
    have hre : Matrix.det (Matrix.of fun i j : Fin (n + r + 1) ↦ pderiv (σ' j) (f' i).1) =
        e_mv J₀.det := by
      have hsub : (Matrix.of fun i j : Fin (n + r + 1) ↦ pderiv (σ' j) (f' i).1).reindex
          e_rel.symm e_rel.symm =
          (e_mv : MvPolynomial ((Fin n ⊕ Fin n) ⊕ Unit) D →+*
            MvPolynomial (Fin (n + n + 1)) D).mapMatrix J₀ := by
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, J₀, f', σ',
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
        rw [show (e_mv : MvPolynomial _ D → MvPolynomial _ D) = rename e_fin from rfl,
          pderiv_rename e_fin.injective]; rfl
      rw [← Matrix.det_reindex_self e_rel.symm, hsub, ← RingHom.map_det]; rfl
    have hJ₀12 : J₀.toBlocks₁₂ = 0 := by
      refine Matrix.ext fun a ⟨⟩ ↦ ?_
      change pderiv (Sum.inr ()) (rel₀ (Sum.inl a)) = 0
      rcases a with k | i <;> exact pderiv_rename_compl (by simp)
    have hJ₀22 : J₀.toBlocks₂₂ = Matrix.diagonal (fun _ : Unit ↦ rename Sum.inl t₀) := by
      refine Matrix.ext fun ⟨⟩ ⟨⟩ ↦ ?_
      change pderiv (Sum.inr ()) (X (Sum.inr ()) * rename Sum.inl t₀ - 1) = rename Sum.inl t₀
      rw [map_sub, pderiv_one, sub_zero, pderiv_mul, pderiv_X, Pi.single_eq_same, one_mul,
        pderiv_rename_compl (by simp), mul_zero, add_zero]
    have hJ₁21 : J₀.toBlocks₁₁.toBlocks₂₁ = 0 := by
      refine Matrix.ext fun i l ↦ ?_
      change pderiv (Sum.inl (Sum.inl l)) (rename Sum.inl (rename Sum.inr (g i))) = 0
      rw [pderiv_rename Sum.inl_injective, pderiv_rename_compl (by simp), map_zero]
    have hJ₁11 : J₀.toBlocks₁₁.toBlocks₁₁ =
        Matrix.diagonal (fun _ : Fin n ↦ (C s : MvPolynomial ((Fin n ⊕ Fin n) ⊕ Unit) D)) := by
      refine Matrix.ext fun k l ↦ ?_
      change pderiv (Sum.inl (Sum.inl l)) (rename Sum.inl (h k)) =
        Matrix.diagonal (fun _ : Fin n ↦ C s) k l
      rw [pderiv_rename Sum.inl_injective]
      have hderiv : pderiv (Sum.inl l) (h k) =
          if k = l then (C s : MvPolynomial (Fin n ⊕ Fin n) D) else 0 := by
        simp only [h, scaledTaylorH_def, map_sub, pderiv_C, sub_zero, pderiv_C_mul, map_sum]
        have hsum0 : ∑ j : Fin n, C (G₀ k j) * pderiv (Sum.inl l)
            (X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) D) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            rw [pderiv_X_of_ne (by simp : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inl l), mul_zero]
        rw [hsum0, mul_zero, sub_zero, pderiv_X]
        by_cases hkl : k = l
        · subst hkl; simp
        · rw [Pi.single_eq_of_ne (by simp [hkl]), mul_zero,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkl)]
      rw [hderiv, Matrix.diagonal_apply]
      split_ifs <;> simp
    have hJ₁22 : J₀.toBlocks₁₁.toBlocks₂₂ =
        Matrix.of fun i j : Fin r ↦ rename Sum.inl (rename Sum.inr (pderiv (σ j) (g i))) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply]
      change pderiv (Sum.inl (Sum.inr (σ j))) (rename Sum.inl (rename Sum.inr (g i))) = _
      rw [pderiv_rename Sum.inl_injective, pderiv_rename Sum.inr_injective]
    have hJ₀_det : J₀.det =
        (C s) ^ n * rename Sum.inl (rename Sum.inr (scaledTaylorSPrime f σ N s d y' b)) *
          rename Sum.inl t₀ := by
      rw [← Matrix.fromBlocks_toBlocks J₀, hJ₀12, Matrix.det_fromBlocks_zero₁₂, hJ₀22,
        Matrix.det_diagonal, Fintype.prod_unique]
      congr 1
      rw [← Matrix.fromBlocks_toBlocks J₀.toBlocks₁₁, hJ₁21, Matrix.det_fromBlocks_zero₂₁,
        hJ₁11, hJ₁22, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
      congr 1
      have hr1 :
          (Matrix.of fun i j : Fin r ↦ rename Sum.inl (rename Sum.inr (pderiv (σ j) (g i)))) =
          ((rename (Sum.inl : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Unit)).toRingHom.comp
            (rename (Sum.inr : Fin n → Fin n ⊕ Fin n)).toRingHom).mapMatrix
            (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (g i)) := rfl
      rw [hr1, ← RingHom.map_det]; rfl
    have he_top_mk : ∀ q : MvPolynomial ((Fin n ⊕ Fin n) ⊕ Unit) D,
        e_top (Ideal.Quotient.mk I' (e_mv q)) = e_quot (Ideal.Quotient.mk I_loc q) := fun q ↦ by
      change e_quot ((I_loc.quotientEquivAlg I' e_mv rfl).symm
        (Ideal.Quotient.mk I' (e_mv q))) = _
      have h1 : (I_loc.quotientEquivAlg I' e_mv rfl).symm (Ideal.Quotient.mk I' (e_mv q)) =
          Ideal.Quotient.mk I_loc q := by
        rw [(I_loc.quotientEquivAlg I' e_mv rfl).symm_apply_eq]; rfl
      rw [h1]
    have hu_t₀ : IsUnit (algebraMap (MvPolynomial (Fin n ⊕ Fin n) D ⧸ J) U e_loc) :=
      IsLocalization.Away.algebraMap_isUnit e_loc
    have hu_split : IsUnit (algebraMap (MvPolynomial (Fin n ⊕ Fin n) D ⧸ J) U
          (Ideal.Quotient.mk J (C s))) ∧
        IsUnit (algebraMap (MvPolynomial (Fin n ⊕ Fin n) D ⧸ J) U
          (Ideal.Quotient.mk J (rename Sum.inr (scaledTaylorSPrime f σ N s d y' b)))) := by
      simpa only [e_loc, map_mul, IsUnit.mul_iff] using hu_t₀
    have hunit_img : IsUnit (e_top (Ideal.Quotient.mk I'
        (Matrix.det (Matrix.of fun i j : Fin (n + r + 1) ↦ pderiv (σ' j) (f' i).1) * 1))) := by
      rw [mul_one, hre, he_top_mk, hJ₀_det]
      simp only [map_mul, map_pow]
      rw [show (C s : MvPolynomial ((Fin n ⊕ Fin n) ⊕ Unit) D) = rename Sum.inl (C s) from
          (rename_C _ _).symm,
        show e_quot (Ideal.Quotient.mk I_loc (rename Sum.inl (C s))) =
          algebraMap (MvPolynomial (Fin n ⊕ Fin n) D ⧸ J) U (Ideal.Quotient.mk J (C s)) from
          he_quot (C s),
        show e_quot (Ideal.Quotient.mk I_loc (rename Sum.inl (rename Sum.inr
          (scaledTaylorSPrime f σ N s d y' b)))) = algebraMap (MvPolynomial (Fin n ⊕ Fin n) D ⧸ J)
          U (Ideal.Quotient.mk J (rename Sum.inr (scaledTaylorSPrime f σ N s d y' b))) from
          he_quot _,
        show e_quot (Ideal.Quotient.mk I_loc (rename Sum.inl t₀)) =
          algebraMap (MvPolynomial (Fin n ⊕ Fin n) D ⧸ J) U (Ideal.Quotient.mk J t₀) from
          he_quot t₀]
      exact ((hu_split.1.pow n).mul hu_split.2).mul hu_t₀
    simpa using RingHom.isUnit_map e_top.symm.toRingHom hunit_img
  have hstd : Algebra.IsStandardSmooth D (MvPolynomial (Fin (n + n + 1)) D ⧸ I') :=
    isStandardSmooth_of_single_minor f' σ' hN' hu'
  exact Algebra.IsStandardSmooth.of_algEquiv (R := D) e_top

/-- `E_{s s' s''}` is standard smooth over `D` whenever `d` is regular in `D`
(`main.tex:552`, `577`). -/
theorem isStandardSmooth_away_scaledTaylorQuot
    (hd_reg : d ∈ nonZeroDivisors D)
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)
    (hP_eval : eval y' (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N) =
      d * s)
    (hb : ∀ i, eval y' (f i).1 = d ^ 2 * b i) :
    Algebra.IsStandardSmooth D (Localization.Away (scaledTaylorLocEl f σ N s d y' b)) := by
  classical
  let J := scaledTaylorHG f σ N s d y' b
  let R₀ := MvPolynomial (Fin n ⊕ Fin n) D ⧸ J
  let s₀ := scaledTaylorSPrime f σ N s d y' b
  let s''₀ := scaledTaylorSDoublePrime f σ N s d y'
  let e₁ : R₀ := Ideal.Quotient.mk J (C s * rename Sum.inr s₀)
  let e₂ : R₀ := Ideal.Quotient.mk J (rename Sum.inr s''₀)
  let U := Localization.Away e₁
  let u'' : U := algebraMap R₀ U e₂
  let U'' := Localization.Away u''
  have hstd_U : Algebra.IsStandardSmooth D U :=
    isStandardSmooth_localization_scaledTaylorHG f σ N s d y' b
  have hreg_U : IsSMulRegular U d := Module.Flat.isSMulRegular_of_nonZeroDivisors hd_reg
  have hu_e₁ : IsUnit (algebraMap R₀ U e₁) := IsLocalization.Away.algebraMap_isUnit e₁
  have hu_s : IsUnit (algebraMap D U s) := by
    have hsplit : IsUnit (algebraMap R₀ U (Ideal.Quotient.mk J (C s))) ∧
        IsUnit (algebraMap R₀ U (Ideal.Quotient.mk J (rename Sum.inr s₀))) := by
      simpa only [e₁, map_mul, IsUnit.mul_iff] using hu_e₁
    exact hsplit.1
  let p := scaledTaylorDegree (fun j ↦ (f j).1)
  have hf_mem : ∀ i : Fin r, C (s ^ p) * rename Sum.inl (f i).1 ∈ J := fun i ↦ by
    have hsub : C (s ^ p) * rename Sum.inl (f i).1 -
        C (d ^ 2) * rename Sum.inr (scaledTaylorG f σ N s d y' b i) ∈ J := by
      refine Ideal.span_mono ?_ (scaledTaylor_f_sub_g_mem_h f σ N s d y' b hP_eval hb i)
      rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩
    have hg_mem : C (d ^ 2) * rename Sum.inr (scaledTaylorG f σ N s d y' b i) ∈ J :=
      J.mul_mem_left _ (rename_inr_scaledTaylorG_mem_scaledTaylorHG f σ N s d y' b i)
    simpa using J.add_mem hsub hg_mem
  have hkill_I : ∀ q ∈ I, algebraMap U U'' (algebraMap R₀ U
      (Ideal.Quotient.mk J (rename Sum.inl q))) = 0 := by
    intro q hq
    have hNq : N * q ∈ Ideal.span (Set.range fun i ↦ (f i).1) := by
      simpa [smul_eq_mul] using (Submodule.mem_colon.mp hN) q hq
    have hsp_Nq : C (s ^ p) * rename Sum.inl (N * q) ∈ J := by
      refine Submodule.span_induction (p := fun x _ ↦ C (s ^ p) * rename Sum.inl x ∈ J)
        ?_ (by simp [J.zero_mem])
        (fun x y _ _ hx hy ↦ by rw [map_add, mul_add]; exact J.add_mem hx hy)
        (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, mul_left_comm]; exact J.mul_mem_left _ hx)
        hNq
      rintro _ ⟨i, rfl⟩; exact hf_mem i
    let M := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
    let P := M * N
    have hsp_Pq : C (s ^ p) * rename Sum.inl (P * q) ∈ J := by
      rw [show C (s ^ p) * rename Sum.inl (P * q) =
        rename Sum.inl M * (C (s ^ p) * rename Sum.inl (N * q)) by
          simp only [P, mul_assoc, map_mul]; ring]
      exact J.mul_mem_left _ hsp_Nq
    have hP_sub : C (s ^ P.totalDegree) * rename Sum.inl P - C d * rename Sum.inr s''₀ ∈ J := by
      refine Ideal.span_mono ?_ (scaledTaylor_P_sub_sDoublePrime_mem f σ N s d y' hP_eval)
      rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩
    have hkill_J : C d * C (s ^ p) * rename Sum.inr s''₀ * rename Sum.inl q ∈ J := by
      rw [show C d * C (s ^ p) * rename Sum.inr s''₀ * rename Sum.inl q =
        C (s ^ P.totalDegree) * (C (s ^ p) * rename Sum.inl (P * q)) -
          C (s ^ p) * rename Sum.inl q *
            (C (s ^ P.totalDegree) * rename Sum.inl P - C d * rename Sum.inr s''₀) by
          simp only [map_mul]; ring]
      exact J.sub_mem (J.mul_mem_left _ hsp_Pq) (J.mul_mem_left _ hP_sub)
    have h0_U : algebraMap D U d * (algebraMap D U s ^ p *
        (u'' * algebraMap R₀ U (Ideal.Quotient.mk J (rename Sum.inl q)))) = 0 := by
      have hmk := congrArg (algebraMap R₀ U) (Ideal.Quotient.eq_zero_iff_mem.mpr hkill_J)
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_zero,
        show algebraMap R₀ U (Ideal.Quotient.mk J (C d)) = algebraMap D U d from rfl,
        show algebraMap R₀ U (Ideal.Quotient.mk J (C (s ^ p))) = algebraMap D U s ^ p from
          by rw [← map_pow]; rfl] at hmk
      simpa only [u'', e₂, mul_assoc] using hmk
    have h0_U1 : algebraMap D U s ^ p *
        (u'' * algebraMap R₀ U (Ideal.Quotient.mk J (rename Sum.inl q))) = 0 :=
      hreg_U (by simpa [Algebra.smul_def] using h0_U)
    have h0_U2 : u'' * algebraMap R₀ U (Ideal.Quotient.mk J (rename Sum.inl q)) = 0 :=
      (hu_s.pow p).mul_right_eq_zero.mp h0_U1
    have hu'' : IsUnit (algebraMap U U'' u'') := IsLocalization.Away.algebraMap_isUnit u''
    exact hu''.mul_right_eq_zero.mp (by rw [← map_mul, h0_U2, map_zero])
  have hle : J ≤ scaledTaylorIdeal f σ N s d y' b := by
    rw [scaledTaylorIdeal_def]; exact le_sup_right
  let π : R₀ →ₐ[D] scaledTaylorQuot f σ N s d y' b := Ideal.Quotient.factorₐ D hle
  let φ₀ : R₀ →ₐ[D] Localization.Away (scaledTaylorLocEl f σ N s d y' b) :=
    (IsScalarTower.toAlgHom D (scaledTaylorQuot f σ N s d y' b)
      (Localization.Away (scaledTaylorLocEl f σ N s d y' b))).comp π
  have hloc_eq : π (e₁ * e₂) = scaledTaylorLocEl f σ N s d y' b := by
    rw [map_mul, scaledTaylorLocEl_def]; rfl
  have hu_φ₀_split : IsUnit (φ₀ e₁) ∧ IsUnit (φ₀ e₂) := by
    have h1 : IsUnit (φ₀ (e₁ * e₂)) := by
      simp only [φ₀, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hloc_eq]
      exact IsLocalization.Away.algebraMap_isUnit _
    simpa only [map_mul, IsUnit.mul_iff] using h1
  let φ₁ : U →ₐ[D] Localization.Away (scaledTaylorLocEl f σ N s d y' b) :=
    IsLocalization.Away.liftAlgHom e₁ hu_φ₀_split.1
  have hu_φ₁ : IsUnit (φ₁ u'') := by
    change IsUnit (IsLocalization.Away.lift e₁ hu_φ₀_split.1 (algebraMap R₀ U e₂))
    rw [IsLocalization.Away.lift_eq]; exact hu_φ₀_split.2
  let Φ : U'' →ₐ[D] Localization.Away (scaledTaylorLocEl f σ N s d y' b) :=
    IsLocalization.Away.liftAlgHom u'' hu_φ₁
  let ψ_base : MvPolynomial (Fin n ⊕ Fin n) D →ₐ[D] U'' :=
    (IsScalarTower.toAlgHom D U U'').comp
      ((IsScalarTower.toAlgHom D R₀ U).comp (Ideal.Quotient.mkₐ D J))
  have hker_Q : ∀ x ∈ scaledTaylorIdeal f σ N s d y' b, ψ_base x = 0 := by
    intro x hx
    rw [scaledTaylorIdeal_def] at hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b₀, hb₀, rfl⟩
    rw [map_add]
    have ha0 : ψ_base a = 0 := by
      rw [Ideal.map] at ha
      refine Submodule.span_induction ?_ (map_zero _)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
      rintro _ ⟨q, hq, rfl⟩; exact hkill_I q hq
    have hb0 : ψ_base b₀ = 0 := by
      dsimp only [ψ_base]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hb₀, map_zero, map_zero]
    rw [ha0, hb0, add_zero]
  let ψ₀ : scaledTaylorQuot f σ N s d y' b →ₐ[D] U'' :=
    Ideal.Quotient.liftₐ (scaledTaylorIdeal f σ N s d y' b) ψ_base hker_Q
  have hu_ψ₀ : IsUnit (ψ₀ (scaledTaylorLocEl f σ N s d y' b)) := by
    have heq : ψ₀ (scaledTaylorLocEl f σ N s d y' b) =
        algebraMap U U'' (algebraMap R₀ U e₁) * algebraMap U U'' u'' := by
      rw [scaledTaylorLocEl_def]
      dsimp only [ψ₀, ψ_base, u'', e₁, e₂]
      simp only [Ideal.Quotient.liftₐ_apply, ← map_mul]; rfl
    rw [heq]
    exact (IsUnit.map (algebraMap U U'') hu_e₁).mul (IsLocalization.Away.algebraMap_isUnit u'')
  let Ψ : Localization.Away (scaledTaylorLocEl f σ N s d y' b) →ₐ[D] U'' :=
    IsLocalization.Away.liftAlgHom _ hu_ψ₀
  have hΦΨ : Φ.comp Ψ =
      AlgHom.id D (Localization.Away (scaledTaylorLocEl f σ N s d y' b)) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (scaledTaylorLocEl f σ N s d y' b))
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun q ↦ ?_
    change Φ (Ψ (algebraMap (scaledTaylorQuot f σ N s d y' b) _
        (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) q))) =
      algebraMap (scaledTaylorQuot f σ N s d y' b) _
        (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) q)
    rw [show Ψ (algebraMap (scaledTaylorQuot f σ N s d y' b) _
          (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) q)) =
        algebraMap U U'' (algebraMap R₀ U (Ideal.Quotient.mk J q)) by
      dsimp only [Ψ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl]
    rw [show Φ (algebraMap U U'' (algebraMap R₀ U (Ideal.Quotient.mk J q))) =
        φ₁ (algebraMap R₀ U (Ideal.Quotient.mk J q)) by
      dsimp only [Φ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl]
    rw [show φ₁ (algebraMap R₀ U (Ideal.Quotient.mk J q)) = φ₀ (Ideal.Quotient.mk J q) by
      dsimp only [φ₁]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl]
    rfl
  have hΨΦ : Ψ.comp Φ = AlgHom.id D U'' := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers u'')
    apply IsLocalization.ringHom_ext (Submonoid.powers e₁)
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun q ↦ ?_
    change Ψ (Φ (algebraMap U U'' (algebraMap R₀ U (Ideal.Quotient.mk J q)))) =
      algebraMap U U'' (algebraMap R₀ U (Ideal.Quotient.mk J q))
    rw [show Φ (algebraMap U U'' (algebraMap R₀ U (Ideal.Quotient.mk J q))) =
        φ₁ (algebraMap R₀ U (Ideal.Quotient.mk J q)) by
      dsimp only [Φ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl]
    rw [show φ₁ (algebraMap R₀ U (Ideal.Quotient.mk J q)) = φ₀ (Ideal.Quotient.mk J q) by
      dsimp only [φ₁]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl]
    change Ψ (algebraMap (scaledTaylorQuot f σ N s d y' b) _
        (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) q)) =
      algebraMap U U'' (algebraMap R₀ U (Ideal.Quotient.mk J q))
    dsimp only [Ψ]; rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl
  have hstd_U'' : Algebra.IsStandardSmooth U U'' := Algebra.IsStandardSmooth.localization_away u''
  have hstd_DU'' : Algebra.IsStandardSmooth D U'' := Algebra.IsStandardSmooth.trans D U U''
  exact Algebra.IsStandardSmooth.of_algEquiv (R := D) (AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ)

section UniversalLift

variable {R : Type v} [CommRing R] [Algebra D R]

/-- If `d` is regular in `R` and `(y_target, t_target)` solves `f_i(y) = 0` and
`h(y, t) = 0`, then `g_i(t) = 0` (`main.tex:550`). -/
theorem eval_scaledTaylorG_eq_zero_of_mul_sq
    (hP_eval : eval y' (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N) =
      d * s)
    (hb : ∀ i, eval y' (f i).1 = d ^ 2 * b i) (y_target t_target : Fin n → R)
    (hd_reg : algebraMap D R d ∈ nonZeroDivisors R)
    (hy : ∀ i : Fin r, aeval y_target (f i).1 = 0)
    (hh : ∀ k : Fin n, aeval (Sum.elim y_target t_target)
      (scaledTaylorH s d y' ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')) k) = 0)
    (i : Fin r) :
    aeval t_target (scaledTaylorG f σ N s d y' b i) = 0 := by
  have hker : Ideal.span (Set.range (scaledTaylorH s d y'
      ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')))) ≤
      RingHom.ker (aeval (Sum.elim y_target t_target)).toRingHom :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hh)
  have heval0 : aeval (Sum.elim y_target t_target)
      (C (s ^ scaledTaylorDegree (fun j ↦ (f j).1)) * rename Sum.inl (f i).1 -
        C (d ^ 2) * rename Sum.inr (scaledTaylorG f σ N s d y' b i)) = 0 :=
    hker (scaledTaylor_f_sub_g_mem_h f σ N s d y' b hP_eval hb i)
  have h_inl : aeval (Sum.elim y_target t_target) (rename Sum.inl (f i).1) =
      aeval y_target (f i).1 := by rw [aeval_rename]; rfl
  have h_inr : aeval (Sum.elim y_target t_target)
      (rename Sum.inr (scaledTaylorG f σ N s d y' b i)) =
      aeval t_target (scaledTaylorG f σ N s d y' b i) := by rw [aeval_rename]; rfl
  rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, h_inl, h_inr, hy i, mul_zero, zero_sub,
    neg_eq_zero, map_pow] at heval0
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hd_reg 2)).mp heval0

/-- Universal factoring morphism `E_{s s' s''} →ₐ[D] R` sending `(Y, T) ↦ (y_target, t_target)`
whenever `I(y_target) = 0`, `h(y_target, t_target) = 0`, `g(t_target) = 0`, and
`s, s'₀(t_target), s''₀(t_target)` are units (`main.tex:550`, `554`, `578`). -/
noncomputable def scaledTaylorLift (y_target t_target : Fin n → R)
    (hy : ∀ p ∈ I, aeval y_target p = 0)
    (hh : ∀ k : Fin n, aeval (Sum.elim y_target t_target)
      (scaledTaylorH s d y' ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')) k) = 0)
    (hg : ∀ i : Fin r, aeval t_target (scaledTaylorG f σ N s d y' b i) = 0)
    (hs : IsUnit (algebraMap D R s))
    (hs' : IsUnit (aeval t_target (scaledTaylorSPrime f σ N s d y' b)))
    (hs'' : IsUnit (aeval t_target (scaledTaylorSDoublePrime f σ N s d y'))) :
    Localization.Away (scaledTaylorLocEl f σ N s d y' b) →ₐ[D] R :=
  let φ : MvPolynomial (Fin n ⊕ Fin n) D →ₐ[D] R := aeval (Sum.elim y_target t_target)
  let φQ : scaledTaylorQuot f σ N s d y' b →ₐ[D] R :=
    Ideal.Quotient.liftₐ (scaledTaylorIdeal f σ N s d y' b) φ fun q hq ↦ by
      change φ q = 0
      rw [scaledTaylorIdeal_def] at hq
      rcases Submodule.mem_sup.mp hq with ⟨a, ha, b₀, hb₀, rfl⟩
      rw [map_add]
      have ha0 : φ a = 0 := by
        rw [Ideal.map] at ha
        refine Submodule.span_induction ?_ (map_zero _)
          (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
        rintro _ ⟨p, hp, rfl⟩
        change aeval (Sum.elim y_target t_target) (rename Sum.inl p) = 0
        rw [aeval_rename]; exact hy p hp
      have hb0 : φ b₀ = 0 := by
        rw [scaledTaylorHG_def] at hb₀
        refine Submodule.span_induction ?_ (map_zero _)
          (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hb₀
        rintro _ ⟨k | i, rfl⟩
        · exact hh k
        · change aeval (Sum.elim y_target t_target)
            (rename Sum.inr (scaledTaylorG f σ N s d y' b i)) = 0
          rw [aeval_rename]; exact hg i
      rw [ha0, hb0, add_zero]
  IsLocalization.Away.liftAlgHom (scaledTaylorLocEl f σ N s d y' b)
    (by
      rw [scaledTaylorLocEl_def]
      change IsUnit (φQ (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b)
        (C s * rename Sum.inr (scaledTaylorSPrime f σ N s d y' b) *
          rename Sum.inr (scaledTaylorSDoublePrime f σ N s d y'))))
      simp only [φQ, Ideal.Quotient.liftₐ_apply, φ, map_mul]
      change IsUnit (aeval (Sum.elim y_target t_target) (C s) *
        aeval (Sum.elim y_target t_target) (rename Sum.inr (scaledTaylorSPrime f σ N s d y' b)) *
        aeval (Sum.elim y_target t_target) (rename Sum.inr (scaledTaylorSDoublePrime f σ N s d y')))
      rw [aeval_C, aeval_rename, aeval_rename]
      exact (hs.mul hs').mul hs'')

variable (y_target t_target : Fin n → R) (hy : ∀ p ∈ I, aeval y_target p = 0)
  (hh : ∀ k : Fin n, aeval (Sum.elim y_target t_target)
    (scaledTaylorH s d y' ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')) k) = 0)
  (hg : ∀ i : Fin r, aeval t_target (scaledTaylorG f σ N s d y' b i) = 0)
  (hs : IsUnit (algebraMap D R s))
  (hs' : IsUnit (aeval t_target (scaledTaylorSPrime f σ N s d y' b)))
  (hs'' : IsUnit (aeval t_target (scaledTaylorSDoublePrime f σ N s d y')))

/-- Evaluation of `scaledTaylorLift` on images of polynomials in `D[Y, T]`. -/
@[simp]
theorem scaledTaylorLift_mk (q : MvPolynomial (Fin n ⊕ Fin n) D) :
    scaledTaylorLift f σ N s d y' b y_target t_target hy hh hg hs hs' hs''
        (algebraMap (scaledTaylorQuot f σ N s d y' b)
          (Localization.Away (scaledTaylorLocEl f σ N s d y' b))
          (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) q)) =
      aeval (Sum.elim y_target t_target) q := by
  unfold scaledTaylorLift; dsimp only
  rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]; rfl

/-- Factoring compatibility: `(scaledTaylorLift ...).comp (scaledTaylorIncl ...) = liftₐ I ...`. -/
theorem scaledTaylorLift_comp_incl :
    (scaledTaylorLift f σ N s d y' b y_target t_target hy hh hg hs hs' hs'').comp
        (scaledTaylorIncl f σ N s d y' b) =
      Ideal.Quotient.liftₐ I (aeval y_target) hy := by
  apply Ideal.Quotient.algHom_ext D; ext j
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, scaledTaylorIncl_mk,
    scaledTaylorLift_mk, aeval_rename]
  exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I (aeval y_target) hy) (X j)).symm

/-- `scaledTaylorLift` sends `T_j` to `t_target j`. -/
theorem scaledTaylorLift_inr (j : Fin n) :
    scaledTaylorLift f σ N s d y' b y_target t_target hy hh hg hs hs' hs''
        (algebraMap (scaledTaylorQuot f σ N s d y' b)
          (Localization.Away (scaledTaylorLocEl f σ N s d y' b))
          (Ideal.Quotient.mk (scaledTaylorIdeal f σ N s d y' b) (X (Sum.inr j)))) =
      t_target j := by
  simp

end UniversalLift

end ScaledTaylorSetup

end Papers.arxiv_1508_05511
