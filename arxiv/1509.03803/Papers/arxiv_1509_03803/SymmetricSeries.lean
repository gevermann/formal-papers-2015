module

public import Papers.arxiv_1509_03803.GeneralizedBK
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Symmetric formal power series and refined dual stable Grothendieck polynomials

This module formalizes the ring of symmetric functions, the formal power series generating
functions `s_{λ/μ}`, `g_{λ/μ}`, and `g̃_{λ/μ}(x; t)`, their specializations, single-row and
single-column examples, and the main symmetry theorem from Sections 2.2, 3.1, and 3.2 of
Pavel Galashin, Darij Grinberg, and Gaku Liu, *Refined dual stable Grothendieck polynomials and
generalized Bender-Knuth involutions* (`arXiv:1509.03803v2`, `groth1.tex`).

As throughout `Papers.arxiv_1509_03803`, rows, columns, entries, and indeterminates are indexed
by `ℕ` (0-indexed in place of the 1-indexed `ℕ₊` convention of the source).

## Main declarations

* `IsBoundedDegree`, `IsFinPerm`, `IsFinPermSymmetric`, `IsPermSymmetric`, `IsSymmetricFunction`,
  `symmetricFunctionSubring`: symmetric formal power series in countably many variables and the
  ring `Λ`, together with generation of finite permutations by adjacent transpositions
  (`exists_list_swap_succ_of_isFinPerm`, `isFinPermSymmetric_of_swap_succ`) and equivalence of
  finite-permutation and all-permutation symmetry (`isFinPermSymmetric_iff_isPermSymmetric`).
* `skewSchurSeries`, `dualGrothendieckSeries`, `refinedDualGrothendieck`: the formal power series
  `s_{λ/μ}`, `g_{λ/μ}`, and `g̃_{λ/μ}(x; t)`, bounded-degree theorems, and the finite-variable
  truncation bridge `killCompl_skewSchurSeries_eq_skewSchurPoly` to `TauCeti.skewSchurPoly`.
* `refinedDualGrothendieck_eval_one`, `refinedDualGrothendieck_eval_zero`: specializations of
  `g̃_{λ/μ}(x; t)` at `t = (1, 1, ...)` and `t = (0, 0, ...)`.
* `rename_swap_succ_refinedDualGrothendieck`, `refinedDualGrothendieck_isSymmetricFunction`,
  `refinedDualGrothendieck_mem_symmetricFunctionSubring`,
  `refinedDualGrothendieck_isPermSymmetric`, `dualGrothendieckSeries_mem_symmetricFunctionSubring`,
  `skewSchurSeries_mem_symmetricFunctionSubring`: symmetry of `g̃_{λ/μ}`, `g_{λ/μ}`, and `s_{λ/μ}`.
* `completeHomogSeries`, `elemSymmSeries`, `refinedDualGrothendieck_of_singleRow`,
  `refinedDualGrothendieck_singleRow`, `refinedDualGrothendieck_of_singleCol`,
  `refinedDualGrothendieck_singleCol`: single-row and single-column evaluations.

## Source correspondence (`groth1.tex`)

* Section 2.2 (Proposition 2.1, Proposition 2.2, lines 394–504):
  `IsBoundedDegree`, `IsFinPerm`, `IsFinPermSymmetric`, `IsSymmetricFunction`,
  `symmetricFunctionSubring`, `skewSchurSeries`, `dualGrothendieckSeries`,
  `skewSchurSeries_mem_symmetricFunctionSubring`,
  `dualGrothendieckSeries_mem_symmetricFunctionSubring`.
* Section 3.1 (Example 3.1 (a)–(b), Proposition 3.2 (a)–(b), lines 537–641):
  `refinedDualGrothendieck`, `refinedDualGrothendieck_singleRow`,
  `refinedDualGrothendieck_singleCol`, `refinedDualGrothendieck_eval_one`,
  `refinedDualGrothendieck_eval_zero`.
* Section 3.2 (Theorem 3.3, lines 648–704):
  `exists_list_swap_succ_of_isFinPerm`, `rename_swap_succ_refinedDualGrothendieck`,
  `refinedDualGrothendieck_isSymmetricFunction`,
  `refinedDualGrothendieck_mem_symmetricFunctionSubring`.
-/

public section

namespace Papers.arxiv_1509_03803

open TauCeti

/-! ### Bounded-degree power series and finite permutations -/

/-- A formal power series in countably many variables has **bounded degree** if there exists
`N : ℕ` such that every nonzero monomial has total degree at most `N`. -/
def IsBoundedDegree {R : Type*} [Semiring R] (f : MvPowerSeries ℕ R) : Prop :=
  ∃ N : ℕ, ∀ d : ℕ →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → (d.sum fun _ m ↦ m) ≤ N

/-- Unfolds `IsBoundedDegree`. -/
theorem isBoundedDegree_iff {R : Type*} [Semiring R] {f : MvPowerSeries ℕ R} :
    IsBoundedDegree f ↔
      ∃ N : ℕ, ∀ d : ℕ →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → (d.sum fun _ m ↦ m) ≤ N :=
  Iff.rfl

/-- The zero power series has bounded degree. -/
theorem isBoundedDegree_zero {R : Type*} [Semiring R] :
    IsBoundedDegree (0 : MvPowerSeries ℕ R) :=
  ⟨0, fun _ h ↦ absurd (MvPowerSeries.coeff_zero _) h⟩

/-- A constant power series has bounded degree. -/
theorem isBoundedDegree_C {R : Type*} [Semiring R] (r : R) :
    IsBoundedDegree (MvPowerSeries.C r : MvPowerSeries ℕ R) := by
  refine ⟨0, fun d hd ↦ ?_⟩
  have hzero : d = 0 := by
    by_contra hne
    exact hd (MvPowerSeries.coeff_C_of_ne_zero hne r)
  simp [hzero]

/-- The unit power series has bounded degree. -/
theorem isBoundedDegree_one {R : Type*} [Semiring R] :
    IsBoundedDegree (1 : MvPowerSeries ℕ R) := by
  simpa only [map_one] using isBoundedDegree_C (1 : R)

/-- Bounded-degree power series are closed under addition. -/
theorem IsBoundedDegree.add {R : Type*} [Semiring R] {f g : MvPowerSeries ℕ R}
    (hf : IsBoundedDegree f) (hg : IsBoundedDegree g) : IsBoundedDegree (f + g) := by
  obtain ⟨N₁, hN₁⟩ := hf
  obtain ⟨N₂, hN₂⟩ := hg
  refine ⟨max N₁ N₂, fun d hd ↦ ?_⟩
  rw [map_add] at hd
  by_cases hfd : MvPowerSeries.coeff d f = 0
  · rw [hfd, zero_add] at hd
    exact (hN₂ d hd).trans (le_max_right N₁ N₂)
  · exact (hN₁ d hfd).trans (le_max_left N₁ N₂)

/-- Bounded-degree power series are closed under negation. -/
theorem IsBoundedDegree.neg {R : Type*} [Ring R] {f : MvPowerSeries ℕ R}
    (hf : IsBoundedDegree f) : IsBoundedDegree (-f) := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨N, fun d hd ↦ hN d ?_⟩
  simpa only [map_neg, neg_ne_zero] using hd

/-- Bounded-degree power series are closed under multiplication. -/
theorem IsBoundedDegree.mul {R : Type*} [Semiring R] {f g : MvPowerSeries ℕ R}
    (hf : IsBoundedDegree f) (hg : IsBoundedDegree g) : IsBoundedDegree (f * g) := by
  obtain ⟨N₁, hN₁⟩ := hf
  obtain ⟨N₂, hN₂⟩ := hg
  refine ⟨N₁ + N₂, fun d hd ↦ ?_⟩
  rw [MvPowerSeries.coeff_mul] at hd
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hp
  have hsum : (d.sum fun _ m ↦ m) = (p.1.sum fun _ m ↦ m) + (p.2.sum fun _ m ↦ m) := by
    rw [← hp, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  rw [hsum]
  exact Nat.add_le_add (hN₁ p.1 (left_ne_zero_of_mul hne)) (hN₂ p.2 (right_ne_zero_of_mul hne))

/-- Applying a coefficient ring homomorphism preserves bounded degree. -/
theorem IsBoundedDegree.map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {f : MvPowerSeries ℕ R} (hf : IsBoundedDegree f) :
    IsBoundedDegree (MvPowerSeries.map φ f) := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨N, fun d hd ↦ hN d ?_⟩
  rw [MvPowerSeries.coeff_map] at hd
  exact fun h0 ↦ hd (by rw [h0, map_zero])

/-- A permutation of `ℕ` is **finite** if it fixes all but finitely many elements. -/
def IsFinPerm (σ : Equiv.Perm ℕ) : Prop :=
  {n : ℕ | σ n ≠ n}.Finite

/-- A permutation of `ℕ` is finite if and only if it fixes all indices above some bound `N`. -/
theorem isFinPerm_iff_exists_bound {σ : Equiv.Perm ℕ} :
    IsFinPerm σ ↔ ∃ N : ℕ, ∀ n, N ≤ n → σ n = n := by
  constructor
  · intro h
    refine ⟨(∑ k ∈ h.toFinset, k) + 1, fun n hn ↦ ?_⟩
    by_contra hne
    have hle : n ≤ ∑ k ∈ h.toFinset, k :=
      Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (h.mem_toFinset.mpr hne)
    omega
  · rintro ⟨N, hN⟩
    refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hn (hN n (not_lt.mp hge))

/-- The identity permutation is finite. -/
theorem isFinPerm_one : IsFinPerm (1 : Equiv.Perm ℕ) :=
  isFinPerm_iff_exists_bound.mpr ⟨0, fun _ _ ↦ rfl⟩

/-- Every transposition on `ℕ` is a finite permutation. -/
theorem isFinPerm_swap (i j : ℕ) : IsFinPerm (Equiv.swap i j) :=
  isFinPerm_iff_exists_bound.mpr ⟨max i j + 1, fun _ hn ↦
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

/-- Finite permutations are closed under composition. -/
theorem IsFinPerm.mul {σ τ : Equiv.Perm ℕ} (hσ : IsFinPerm σ) (hτ : IsFinPerm τ) :
    IsFinPerm (σ * τ) := by
  obtain ⟨N₁, hN₁⟩ := isFinPerm_iff_exists_bound.mp hσ
  obtain ⟨N₂, hN₂⟩ := isFinPerm_iff_exists_bound.mp hτ
  refine isFinPerm_iff_exists_bound.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  change σ (τ n) = n
  rw [hN₂ n (le_trans (le_max_right N₁ N₂) hn), hN₁ n (le_trans (le_max_left N₁ N₂) hn)]

/-- Finite permutations are closed under inversion. -/
theorem IsFinPerm.inv {σ : Equiv.Perm ℕ} (hσ : IsFinPerm σ) : IsFinPerm σ⁻¹ := by
  obtain ⟨N, hN⟩ := isFinPerm_iff_exists_bound.mp hσ
  refine isFinPerm_iff_exists_bound.mpr ⟨N, fun n hn ↦ ?_⟩
  exact σ.injective (by change σ (σ.symm n) = σ n; rw [σ.apply_symm_apply, hN n hn])

private lemma swap_eq_conj_succ {a b : ℕ} (hab : a < b) :
    Equiv.swap a (b + 1) =
      Equiv.swap b (b + 1) * Equiv.swap a b * Equiv.swap b (b + 1) := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

private lemma exists_list_swap_succ_of_swap_le {a b : ℕ} (h : a ≤ b) :
    ∃ l : List ℕ, Equiv.swap a b = (l.map fun i ↦ Equiv.swap i (i + 1)).prod := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h
    exact ⟨[], by simp [Equiv.Perm.one_def]⟩
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact ⟨[], by simp [Equiv.Perm.one_def]⟩
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
      · exact ⟨[a], by simp⟩
      · obtain ⟨l, hl⟩ := ih hlt'.le
        refine ⟨[b] ++ l ++ [b], ?_⟩
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← hl]
        exact swap_eq_conj_succ hlt'

private lemma exists_list_swap_succ_of_swap (a b : ℕ) :
    ∃ l : List ℕ, Equiv.swap a b = (l.map fun i ↦ Equiv.swap i (i + 1)).prod := by
  rcases le_total a b with h | h
  · exact exists_list_swap_succ_of_swap_le h
  · rw [Equiv.swap_comm]; exact exists_list_swap_succ_of_swap_le h

private lemma exists_list_swap_succ_of_bound (N : ℕ) :
    ∀ σ : Equiv.Perm ℕ, (∀ n, N ≤ n → σ n = n) →
      ∃ l : List ℕ, σ = (l.map fun i ↦ Equiv.swap i (i + 1)).prod := by
  induction N with
  | zero =>
    intro σ hσ
    exact ⟨[], Equiv.ext fun n ↦ hσ n (Nat.zero_le n)⟩
  | succ N ih =>
    intro σ hσ
    let k := σ N
    have hk : k ≤ N := by
      by_contra hgt
      have heq : k = N := σ.injective (hσ k (by omega))
      omega
    let τ : Equiv.Perm ℕ := Equiv.swap k N * σ
    have hτ : ∀ n, N ≤ n → τ n = n := fun n hn ↦ by
      change Equiv.swap k N (σ n) = n
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · exact Equiv.swap_apply_left k N
      · rw [hσ n hlt]; exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    obtain ⟨l₁, hl₁⟩ := exists_list_swap_succ_of_swap k N
    obtain ⟨l₂, hl₂⟩ := ih τ hτ
    refine ⟨l₁ ++ l₂, ?_⟩
    rw [List.map_append, List.prod_append, ← hl₁, ← hl₂]
    change σ = Equiv.swap k N * (Equiv.swap k N * σ)
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Every finite permutation of `ℕ` is a finite product of adjacent transpositions
`Equiv.swap i (i + 1)`. -/
theorem exists_list_swap_succ_of_isFinPerm {σ : Equiv.Perm ℕ} (hσ : IsFinPerm σ) :
    ∃ l : List ℕ, σ = (l.map fun i ↦ Equiv.swap i (i + 1)).prod := by
  obtain ⟨N, hN⟩ := isFinPerm_iff_exists_bound.mp hσ
  exact exists_list_swap_succ_of_bound N σ hN

/-! ### Symmetry of formal power series and the ring `Λ` -/

/-- Renaming a power series by a permutation `σ` pulls coefficients back along
`equivMapDomain σ.symm`. -/
theorem coeff_rename_perm {R : Type*} [CommSemiring R] (σ : Equiv.Perm ℕ)
    (f : MvPowerSeries ℕ R) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename σ f) =
      MvPowerSeries.coeff (d.equivMapDomain σ.symm) f := by
  rw [MvPowerSeries.coeff_rename]
  refine Finset.sum_eq_single (d.equivMapDomain σ.symm) ?_ ?_
  · intro x hx hne
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      ← Finsupp.equivMapDomain_eq_mapDomain σ] at hx
    exfalso
    apply hne
    rw [← hx, ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]
  · intro hnot
    exfalso
    apply hnot
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      ← Finsupp.equivMapDomain_eq_mapDomain σ, ← Finsupp.equivMapDomain_trans,
      Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]

private lemma rename_mul_perm {R : Type*} [CommSemiring R] (σ τ : Equiv.Perm ℕ)
    (f : MvPowerSeries ℕ R) :
    MvPowerSeries.rename (⇑(σ * τ)) f =
      MvPowerSeries.rename (⇑σ) (MvPowerSeries.rename (⇑τ) f) := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_rename_perm, coeff_rename_perm, coeff_rename_perm, ← Finsupp.equivMapDomain_trans]
  rfl

/-- A formal power series in countably many variables is **finite-permutation symmetric** if it is
invariant under every finite permutation of its indeterminates. -/
def IsFinPermSymmetric {R : Type*} [CommSemiring R] (f : MvPowerSeries ℕ R) : Prop :=
  ∀ σ : Equiv.Perm ℕ, IsFinPerm σ → MvPowerSeries.rename σ f = f

theorem isFinPermSymmetric_def {R : Type*} [CommSemiring R] {f : MvPowerSeries ℕ R} :
    IsFinPermSymmetric f ↔ ∀ σ : Equiv.Perm ℕ, IsFinPerm σ → MvPowerSeries.rename σ f = f :=
  Iff.rfl

/-- A formal power series in countably many variables is **permutation symmetric** if it is
invariant under every permutation of its indeterminates. -/
def IsPermSymmetric {R : Type*} [CommSemiring R] (f : MvPowerSeries ℕ R) : Prop :=
  ∀ σ : Equiv.Perm ℕ, MvPowerSeries.rename σ f = f

theorem isPermSymmetric_def {R : Type*} [CommSemiring R] {f : MvPowerSeries ℕ R} :
    IsPermSymmetric f ↔ ∀ σ : Equiv.Perm ℕ, MvPowerSeries.rename σ f = f := Iff.rfl

/-- A formal power series is a **symmetric function** if it has bounded degree and is invariant
under all finite permutations of its indeterminates. -/
def IsSymmetricFunction {R : Type*} [CommSemiring R] (f : MvPowerSeries ℕ R) : Prop :=
  IsBoundedDegree f ∧ IsFinPermSymmetric f

theorem isSymmetricFunction_def {R : Type*} [CommSemiring R] {f : MvPowerSeries ℕ R} :
    IsSymmetricFunction f ↔ IsBoundedDegree f ∧ IsFinPermSymmetric f := Iff.rfl

/-- Invariance under all adjacent transpositions `Equiv.swap i (i + 1)` implies invariance under
all finite permutations. -/
theorem isFinPermSymmetric_of_swap_succ {R : Type*} [CommSemiring R] {f : MvPowerSeries ℕ R}
    (h : ∀ i : ℕ, MvPowerSeries.rename (Equiv.swap i (i + 1)) f = f) :
    IsFinPermSymmetric f := by
  intro σ hσ
  obtain ⟨l, rfl⟩ := exists_list_swap_succ_of_isFinPerm hσ
  clear hσ
  induction l with
  | nil =>
    change MvPowerSeries.rename id f = f
    exact MvPowerSeries.rename_id_apply f
  | cons i tl ih =>
    rw [List.map_cons, List.prod_cons, rename_mul_perm, ih, h i]

private lemma exists_isFinPerm_agree_on (S : Finset ℕ) (π : Equiv.Perm ℕ) :
    ∃ τ : Equiv.Perm ℕ, IsFinPerm τ ∧ ∀ x ∈ S, τ x = π x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, isFinPerm_one, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨τ, hτ, hagree⟩ := ih
    refine ⟨Equiv.swap (τ a) (π a) * τ, (isFinPerm_swap _ _).mul hτ, fun x hx ↦ ?_⟩
    change Equiv.swap (τ a) (π a) (τ x) = π x
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact Equiv.swap_apply_left (τ x) (π x)
    · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
      have h1 : τ x ≠ τ a := fun h ↦ hxa (τ.injective h)
      have h2 : τ x ≠ π a := by
        rw [hagree x hxs]
        exact fun h ↦ hxa (π.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hagree x hxs]

/-- For formal power series in countably many variables, invariance under finite permutations is
equivalent to invariance under arbitrary permutations. -/
theorem isFinPermSymmetric_iff_isPermSymmetric {R : Type*} [CommSemiring R]
    {f : MvPowerSeries ℕ R} :
    IsFinPermSymmetric f ↔ IsPermSymmetric f := by
  constructor
  · intro hf σ
    refine MvPowerSeries.ext fun d ↦ ?_
    rw [coeff_rename_perm]
    obtain ⟨τ, hτ, hagree⟩ := exists_isFinPerm_agree_on d.support σ.symm
    have hdom : d.equivMapDomain σ.symm = d.equivMapDomain τ := by
      rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
      exact Finsupp.mapDomain_congr fun x hx ↦ (hagree x hx).symm
    have hinv : MvPowerSeries.rename (⇑τ⁻¹) f = f := hf τ⁻¹ hτ.inv
    have hcoeff : MvPowerSeries.coeff d (MvPowerSeries.rename (⇑τ⁻¹) f) =
        MvPowerSeries.coeff d f := congrArg (MvPowerSeries.coeff d) hinv
    rw [coeff_rename_perm] at hcoeff
    simpa only [hdom, Equiv.Perm.inv_def, Equiv.symm_symm] using hcoeff
  · intro hf σ _
    exact hf σ

/-- Finite-permutation symmetry is preserved by ring homomorphisms on coefficients. -/
theorem IsFinPermSymmetric.map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {f : MvPowerSeries ℕ R} (hf : IsFinPermSymmetric f) :
    IsFinPermSymmetric (MvPowerSeries.map φ f) := fun σ hσ ↦ by
  rw [MvPowerSeries.rename_map, hf σ hσ]

/-- Symmetric functions are preserved by ring homomorphisms on coefficients. -/
theorem IsSymmetricFunction.map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {f : MvPowerSeries ℕ R} (hf : IsSymmetricFunction f) :
    IsSymmetricFunction (MvPowerSeries.map φ f) :=
  ⟨hf.1.map φ, hf.2.map φ⟩

/-- The ring `Λ` of symmetric functions over a commutative ring `R`, realized as a subring of
`MvPowerSeries ℕ R`. -/
def symmetricFunctionSubring (R : Type*) [CommRing R] : Subring (MvPowerSeries ℕ R) where
  carrier := {f | IsSymmetricFunction f}
  mul_mem' hf hg :=
    ⟨hf.1.mul hg.1, fun σ hσ ↦ by rw [map_mul, hf.2 σ hσ, hg.2 σ hσ]⟩
  one_mem' := ⟨isBoundedDegree_one, fun _ _ ↦ map_one _⟩
  add_mem' hf hg :=
    ⟨hf.1.add hg.1, fun σ hσ ↦ by rw [map_add, hf.2 σ hσ, hg.2 σ hσ]⟩
  zero_mem' := ⟨isBoundedDegree_zero, fun _ _ ↦ map_zero _⟩
  neg_mem' hf := ⟨hf.1.neg, fun σ hσ ↦ by rw [map_neg, hf.2 σ hσ]⟩

/-- Membership characterization for `symmetricFunctionSubring`. -/
@[simp, grind =]
theorem mem_symmetricFunctionSubring {R : Type*} [CommRing R] {f : MvPowerSeries ℕ R} :
    f ∈ symmetricFunctionSubring R ↔ IsSymmetricFunction f :=
  Iff.rfl

/-! ### Generating power series `s_{λ/μ}`, `g_{λ/μ}`, and `g̃_{λ/μ}` -/

/-- Every content fiber of semistandard skew tableaux of a fixed skew shape is finite. -/
scoped instance finite_content_eq (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {T : SkewSemistandardYoungTableau inner outer // T.content = α} :=
  Finite.of_injective (β := {T : SkewReversePlanePartition inner outer // T.ircont = α})
    (fun T ↦ ⟨SkewReversePlanePartition.ofSkewSSYT T.1,
      (SkewReversePlanePartition.ircont_ofSkewSSYT T.1).trans T.2⟩)
    (fun _ _ h ↦ Subtype.ext (SkewReversePlanePartition.ofSkewSSYT_injective
      (congrArg Subtype.val h)))

/-- The **skew Schur function** `s_{λ/μ}(x_0, x_1, ...)` as a formal power series over `ℤ`. -/
noncomputable def skewSchurSeries (inner outer : YoungDiagram) : MvPowerSeries ℕ ℤ :=
  fun α ↦ (Nat.card {T : SkewSemistandardYoungTableau inner outer // T.content = α} : ℤ)

/-- Coefficient formula for `skewSchurSeries`. -/
@[simp, grind =]
theorem coeff_skewSchurSeries (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    MvPowerSeries.coeff α (skewSchurSeries inner outer) =
      (Nat.card {T : SkewSemistandardYoungTableau inner outer // T.content = α} : ℤ) :=
  (rfl)

/-- The **dual stable Grothendieck polynomial** `g_{λ/μ}(x_0, x_1, ...)` as a formal power series
over `ℤ`. -/
noncomputable def dualGrothendieckSeries (inner outer : YoungDiagram) : MvPowerSeries ℕ ℤ :=
  fun α ↦ (Nat.card {T : SkewReversePlanePartition inner outer // T.ircont = α} : ℤ)

/-- Coefficient formula for `dualGrothendieckSeries`. -/
@[simp, grind =]
theorem coeff_dualGrothendieckSeries (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    MvPowerSeries.coeff α (dualGrothendieckSeries inner outer) =
      (Nat.card {T : SkewReversePlanePartition inner outer // T.ircont = α} : ℤ) :=
  (rfl)

/-- The **refined dual stable Grothendieck polynomial** `g̃_{λ/μ}(x; t)` as a formal power series
in `x = (x_0, x_1, ...)` with polynomial coefficients in `t = (t_0, t_1, ...)`. -/
noncomputable def refinedDualGrothendieck (inner outer : YoungDiagram) :
    MvPowerSeries ℕ (MvPolynomial ℕ ℤ) :=
  fun α ↦ ∑ᶠ T : {T : SkewReversePlanePartition inner outer // T.ircont = α},
    MvPolynomial.monomial T.1.ceq (1 : ℤ)

/-- Coefficient formula for `refinedDualGrothendieck`. -/
@[simp, grind =]
theorem coeff_refinedDualGrothendieck (inner outer : YoungDiagram) (α : ℕ →₀ ℕ) :
    MvPowerSeries.coeff α (refinedDualGrothendieck inner outer) =
      ∑ᶠ T : {T : SkewReversePlanePartition inner outer // T.ircont = α},
        MvPolynomial.monomial T.1.ceq (1 : ℤ) :=
  (rfl)

/-- Finite-sum form of `coeff_refinedDualGrothendieck` given any `Fintype` instance on the
`ircont` fiber. -/
theorem coeff_refinedDualGrothendieck_eq_sum (inner outer : YoungDiagram) (α : ℕ →₀ ℕ)
    [Fintype {T : SkewReversePlanePartition inner outer // T.ircont = α}] :
    MvPowerSeries.coeff α (refinedDualGrothendieck inner outer) =
      ∑ T : {T : SkewReversePlanePartition inner outer // T.ircont = α},
        MvPolynomial.monomial T.1.ceq (1 : ℤ) :=
  finsum_eq_sum_of_fintype _

/-- Double-coefficient formula: the coefficient of `t^β x^α` in `g̃_{λ/μ}(x; t)` counts skew reverse
plane partitions of shape `outer / inner` with `ircont = α` and `ceq = β`. -/
theorem coeff_coeff_refinedDualGrothendieck (inner outer : YoungDiagram) (α β : ℕ →₀ ℕ) :
    (MvPowerSeries.coeff α (refinedDualGrothendieck inner outer)).coeff β =
      (Nat.card {T : SkewReversePlanePartition inner outer // T.ircont = α ∧ T.ceq = β} : ℤ) := by
  classical
  let _ : Fintype {T : SkewReversePlanePartition inner outer // T.ircont = α} :=
    Fintype.ofFinite _
  rw [coeff_refinedDualGrothendieck_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_boole]
  have heq : {T : {T : SkewReversePlanePartition inner outer // T.ircont = α} // T.1.ceq = β} ≃
      {T : SkewReversePlanePartition inner outer // T.ircont = α ∧ T.ceq = β} :=
    { toFun := fun ⟨⟨T, hα⟩, hβ⟩ ↦ ⟨T, hα, hβ⟩
      invFun := fun ⟨T, hα, hβ⟩ ↦ ⟨⟨T, hα⟩, hβ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `refinedDualGrothendieck` has bounded degree at most `outer.card - inner.card`. -/
theorem isBoundedDegree_refinedDualGrothendieck (inner outer : YoungDiagram) :
    IsBoundedDegree (refinedDualGrothendieck inner outer) := by
  refine ⟨outer.card - inner.card, fun α hα ↦ ?_⟩
  rw [coeff_refinedDualGrothendieck] at hα
  by_contra hgt
  have hempty : IsEmpty {T : SkewReversePlanePartition inner outer // T.ircont = α} :=
    ⟨fun ⟨T, hT⟩ ↦ hgt (hT ▸ T.sum_ircont_le)⟩
  exact hα (finsum_of_isEmpty _)

/-- Every nonzero monomial of `skewSchurSeries` has total degree `outer.card - inner.card`. -/
theorem sum_eq_card_sub_of_coeff_skewSchurSeries_ne_zero {inner outer : YoungDiagram}
    {α : ℕ →₀ ℕ} (hα : MvPowerSeries.coeff α (skewSchurSeries inner outer) ≠ 0) :
    (α.sum fun _ m ↦ m) = outer.card - inner.card := by
  rw [coeff_skewSchurSeries, Nat.cast_ne_zero, Nat.card_ne_zero] at hα
  obtain ⟨T, rfl⟩ := hα.1
  have h := (SkewReversePlanePartition.ofSkewSSYT T).sum_ceq_add_sum_ircont
  have hceq : (SkewReversePlanePartition.ofSkewSSYT T).ceq = 0 :=
    (SkewReversePlanePartition.exists_ofSkewSSYT_iff_ceq_eq_zero _).mp ⟨T, rfl⟩
  rw [hceq, Finsupp.sum_zero_index, zero_add, SkewReversePlanePartition.ircont_ofSkewSSYT] at h
  exact h

/-- `skewSchurSeries` has bounded degree at most `outer.card - inner.card`. -/
theorem isBoundedDegree_skewSchurSeries (inner outer : YoungDiagram) :
    IsBoundedDegree (skewSchurSeries inner outer) :=
  ⟨outer.card - inner.card, fun _ hα ↦
    (sum_eq_card_sub_of_coeff_skewSchurSeries_ne_zero hα).le⟩

/-- `dualGrothendieckSeries` has bounded degree at most `outer.card - inner.card`. -/
theorem isBoundedDegree_dualGrothendieckSeries (inner outer : YoungDiagram) :
    IsBoundedDegree (dualGrothendieckSeries inner outer) := by
  refine ⟨outer.card - inner.card, fun α hα ↦ ?_⟩
  rw [coeff_dualGrothendieckSeries, Nat.cast_ne_zero, Nat.card_ne_zero] at hα
  obtain ⟨T, rfl⟩ := hα.1
  exact T.sum_ircont_le

/-- Truncating `skewSchurSeries` to the first `d` variables via `MvPowerSeries.killCompl`
recovers `TauCeti.skewSchurPoly` identically. -/
theorem killCompl_skewSchurSeries_eq_skewSchurPoly (d : ℕ) (inner outer : YoungDiagram) :
    MvPowerSeries.killCompl (Fin.valEmbedding : Fin d ↪ ℕ) (skewSchurSeries inner outer) =
      (TauCeti.skewSchurPoly d ℤ inner outer : MvPowerSeries (Fin d) ℤ) := by
  refine MvPowerSeries.ext fun α ↦ ?_
  rw [MvPowerSeries.coeff_killCompl, coeff_skewSchurSeries, MvPolynomial.coeff_coe,
    TauCeti.coeff_skewSchurPoly]
  congr 1
  refine Nat.card_congr
    { toFun := fun ⟨T, hT⟩ ↦
        ⟨⟨T, fun i j hij ↦ by
          have hpos : 0 < T.content (T i j) := by
            rw [SkewSemistandardYoungTableau.content_apply]
            exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hij, rfl⟩⟩
          have hsupp : T i j ∈ (Finsupp.embDomain Fin.valEmbedding α).support := by
            rw [← hT, Finsupp.mem_support_iff]; exact hpos.ne'
          rw [Finsupp.support_embDomain, Finset.mem_map] at hsupp
          obtain ⟨k, _, hk⟩ := hsupp
          exact hk ▸ k.isLt⟩,
        by
          ext k
          rw [BoundedSkewSSYT.weight_apply, hT]
          exact Finsupp.embDomain_apply_self Fin.valEmbedding α k⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T.1, by
        rw [← T.mapDomain_weight, hT, Finsupp.embDomain_eq_mapDomain]; rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-! ### Specializations of `g̃_{λ/μ}` (Proposition 3.2) -/

/-- Specializing `t = (1, 1, ...)` sends the refined dual stable Grothendieck polynomial
`g̃_{λ/μ}(x; t)` to the dual stable Grothendieck polynomial `g_{λ/μ}(x)`. -/
theorem refinedDualGrothendieck_eval_one (inner outer : YoungDiagram) :
    MvPowerSeries.map (MvPolynomial.eval (fun _ : ℕ ↦ (1 : ℤ)))
      (refinedDualGrothendieck inner outer) = dualGrothendieckSeries inner outer := by
  refine MvPowerSeries.ext fun α ↦ ?_
  let _ : Fintype {T : SkewReversePlanePartition inner outer // T.ircont = α} :=
    Fintype.ofFinite _
  rw [MvPowerSeries.coeff_map, coeff_refinedDualGrothendieck_eq_sum,
    coeff_dualGrothendieckSeries, map_sum]
  have hterm : ∀ T : {T : SkewReversePlanePartition inner outer // T.ircont = α},
      MvPolynomial.eval (fun _ : ℕ ↦ (1 : ℤ)) (MvPolynomial.monomial T.1.ceq (1 : ℤ)) = 1 :=
    fun T ↦ by
      rw [MvPolynomial.eval_monomial, one_mul]
      exact Finset.prod_eq_one fun _ _ ↦ one_pow _
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

private lemma eval_zero_monomial_one (c : ℕ →₀ ℕ) :
    MvPolynomial.eval (fun _ : ℕ ↦ (0 : ℤ)) (MvPolynomial.monomial c (1 : ℤ)) =
      if c = 0 then 1 else 0 := by
  split_ifs with hc
  · subst hc; simp
  · rw [MvPolynomial.eval_monomial, one_mul]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hc
    exact Finset.prod_eq_zero hi (zero_pow (Finsupp.mem_support_iff.mp hi))

/-- Specializing `t = (0, 0, ...)` sends the refined dual stable Grothendieck polynomial
`g̃_{λ/μ}(x; t)` to the skew Schur function `s_{λ/μ}(x)`. -/
theorem refinedDualGrothendieck_eval_zero (inner outer : YoungDiagram) :
    MvPowerSeries.map (MvPolynomial.eval (fun _ : ℕ ↦ (0 : ℤ)))
      (refinedDualGrothendieck inner outer) = skewSchurSeries inner outer := by
  refine MvPowerSeries.ext fun α ↦ ?_
  classical
  let _ : Fintype {T : SkewReversePlanePartition inner outer // T.ircont = α} :=
    Fintype.ofFinite _
  rw [MvPowerSeries.coeff_map, coeff_refinedDualGrothendieck_eq_sum,
    coeff_skewSchurSeries, map_sum]
  simp_rw [eval_zero_monomial_one, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  refine Nat.card_congr ?_
  refine (Equiv.ofBijective
    (fun S : {S : SkewSemistandardYoungTableau inner outer // S.content = α} ↦
      ⟨⟨SkewReversePlanePartition.ofSkewSSYT S.1,
        (SkewReversePlanePartition.ircont_ofSkewSSYT S.1).trans S.2⟩,
       (SkewReversePlanePartition.exists_ofSkewSSYT_iff_ceq_eq_zero _).mp ⟨S.1, rfl⟩⟩) ?_).symm
  refine ⟨fun S₁ S₂ h ↦ ?_, fun ⟨⟨T, hα⟩, hceq⟩ ↦ ?_⟩
  · exact Subtype.ext (SkewReversePlanePartition.ofSkewSSYT_injective
      (congrArg (fun x ↦ x.1.1) h))
  · obtain ⟨S, rfl⟩ := (SkewReversePlanePartition.exists_ofSkewSSYT_iff_ceq_eq_zero T).mpr hceq
    exact ⟨⟨S, (SkewReversePlanePartition.ircont_ofSkewSSYT S).symm.trans hα⟩, rfl⟩

/-! ### Symmetry of `g̃_{λ/μ}`, `g_{λ/μ}`, and `s_{λ/μ}` (Theorem 3.3) -/

/-- The refined dual stable Grothendieck polynomial `g̃_{λ/μ}(x; t)` is invariant under every
adjacent transposition `Equiv.swap i (i + 1)` of the `x`-variables. -/
theorem rename_swap_succ_refinedDualGrothendieck (inner outer : YoungDiagram) (i : ℕ) :
    MvPowerSeries.rename (Equiv.swap i (i + 1)) (refinedDualGrothendieck inner outer) =
      refinedDualGrothendieck inner outer := by
  refine MvPowerSeries.ext fun α ↦ ?_
  rw [coeff_rename_perm, Equiv.symm_swap, coeff_refinedDualGrothendieck,
    coeff_refinedDualGrothendieck]
  let e : {T : SkewReversePlanePartition inner outer // T.ircont = α} ≃
      {T : SkewReversePlanePartition inner outer //
        T.ircont = α.equivMapDomain (Equiv.swap i (i + 1))} :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T.genBK i, by rw [T.ircont_genBK, hT]⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨T.genBK i, by
        ext k
        rw [T.ircont_genBK_apply, hT, Finsupp.equivMapDomain_apply, Equiv.symm_swap,
          Equiv.swap_apply_self]⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (T.genBK_genBK i)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (T.genBK_genBK i) }
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun T ↦ congrArg (fun c ↦ MvPolynomial.monomial c (1 : ℤ)) (T.1.ceq_genBK i)

/-- The refined dual stable Grothendieck polynomial `g̃_{λ/μ}(x; t)` is invariant under all finite
permutations of the `x`-variables. -/
theorem refinedDualGrothendieck_isFinPermSymmetric (inner outer : YoungDiagram) :
    IsFinPermSymmetric (refinedDualGrothendieck inner outer) :=
  isFinPermSymmetric_of_swap_succ (rename_swap_succ_refinedDualGrothendieck inner outer)

/-- The refined dual stable Grothendieck polynomial `g̃_{λ/μ}(x; t)` is invariant under all
permutations of the `x`-variables. -/
theorem refinedDualGrothendieck_isPermSymmetric (inner outer : YoungDiagram) :
    IsPermSymmetric (refinedDualGrothendieck inner outer) :=
  isFinPermSymmetric_iff_isPermSymmetric.mp
    (refinedDualGrothendieck_isFinPermSymmetric inner outer)

/-- **Main symmetry theorem**: for every skew partition `outer / inner`, the refined dual stable
Grothendieck polynomial `g̃_{λ/μ}(x; t)` is a symmetric function in `x`. -/
theorem refinedDualGrothendieck_isSymmetricFunction (inner outer : YoungDiagram) :
    IsSymmetricFunction (refinedDualGrothendieck inner outer) :=
  ⟨isBoundedDegree_refinedDualGrothendieck inner outer,
    refinedDualGrothendieck_isFinPermSymmetric inner outer⟩

/-- For every skew partition `outer / inner`, `g̃_{λ/μ}(x; t)` belongs to the ring of symmetric
functions over `ℤ[t_0, t_1, ...]`. -/
theorem refinedDualGrothendieck_mem_symmetricFunctionSubring (inner outer : YoungDiagram) :
    refinedDualGrothendieck inner outer ∈ symmetricFunctionSubring (MvPolynomial ℕ ℤ) :=
  refinedDualGrothendieck_isSymmetricFunction inner outer

/-- For every skew partition `outer / inner`, the dual stable Grothendieck polynomial `g_{λ/μ}`
is a symmetric function. -/
theorem dualGrothendieckSeries_isSymmetricFunction (inner outer : YoungDiagram) :
    IsSymmetricFunction (dualGrothendieckSeries inner outer) := by
  rw [← refinedDualGrothendieck_eval_one]
  exact (refinedDualGrothendieck_isSymmetricFunction inner outer).map _

/-- For every skew partition `outer / inner`, `g_{λ/μ} ∈ Λ`. -/
theorem dualGrothendieckSeries_mem_symmetricFunctionSubring (inner outer : YoungDiagram) :
    dualGrothendieckSeries inner outer ∈ symmetricFunctionSubring ℤ :=
  dualGrothendieckSeries_isSymmetricFunction inner outer

/-- For every skew partition `outer / inner`, `g_{λ/μ}` is invariant under all permutations of
the `x`-variables. -/
theorem dualGrothendieckSeries_isPermSymmetric (inner outer : YoungDiagram) :
    IsPermSymmetric (dualGrothendieckSeries inner outer) :=
  isFinPermSymmetric_iff_isPermSymmetric.mp
    (dualGrothendieckSeries_isSymmetricFunction inner outer).2

/-- For every skew partition `outer / inner`, the skew Schur function `s_{λ/μ}` is a symmetric
function. -/
theorem skewSchurSeries_isSymmetricFunction (inner outer : YoungDiagram) :
    IsSymmetricFunction (skewSchurSeries inner outer) := by
  rw [← refinedDualGrothendieck_eval_zero]
  exact (refinedDualGrothendieck_isSymmetricFunction inner outer).map _

/-- For every skew partition `outer / inner`, `s_{λ/μ} ∈ Λ`. -/
theorem skewSchurSeries_mem_symmetricFunctionSubring (inner outer : YoungDiagram) :
    skewSchurSeries inner outer ∈ symmetricFunctionSubring ℤ :=
  skewSchurSeries_isSymmetricFunction inner outer

/-- For every skew partition `outer / inner`, `s_{λ/μ}` is invariant under all permutations of
the `x`-variables. -/
theorem skewSchurSeries_isPermSymmetric (inner outer : YoungDiagram) :
    IsPermSymmetric (skewSchurSeries inner outer) :=
  isFinPermSymmetric_iff_isPermSymmetric.mp
    (skewSchurSeries_isSymmetricFunction inner outer).2

/-! ### Complete homogeneous and elementary symmetric series (Example 3.1) -/

/-- The `n`-th complete homogeneous symmetric formal power series `h_n(x_0, x_1, ...)`:
the sum of all monomials of total degree `n`. -/
def completeHomogSeries {R : Type*} [Zero R] [One R] (n : ℕ) : MvPowerSeries ℕ R :=
  fun α ↦ if (α.sum fun _ m ↦ m) = n then 1 else 0

/-- Coefficient formula for `completeHomogSeries`. -/
@[simp, grind =]
theorem coeff_completeHomogSeries {R : Type*} [Semiring R] (n : ℕ) (α : ℕ →₀ ℕ) :
    MvPowerSeries.coeff α (completeHomogSeries (R := R) n) =
      if (α.sum fun _ m ↦ m) = n then 1 else 0 :=
  (rfl)

/-- The `n`-th elementary symmetric formal power series `e_n(x_0, x_1, ...)`:
the sum of all squarefree monomials of total degree `n`. -/
def elemSymmSeries {R : Type*} [Zero R] [One R] (n : ℕ) : MvPowerSeries ℕ R :=
  fun α ↦ if (∀ i ∈ α.support, α i ≤ 1) ∧ (α.sum fun _ m ↦ m) = n then 1 else 0

/-- Coefficient formula for `elemSymmSeries`. -/
@[simp, grind =]
theorem coeff_elemSymmSeries {R : Type*} [Semiring R] (n : ℕ) (α : ℕ →₀ ℕ) :
    MvPowerSeries.coeff α (elemSymmSeries (R := R) n) =
      if (∀ i ∈ α.support, α i ≤ 1) ∧ (α.sum fun _ m ↦ m) = n then 1 else 0 :=
  (rfl)

private lemma forall_mem_support_le_one_iff (α : ℕ →₀ ℕ) :
    (∀ i ∈ α.support, α i ≤ 1) ↔ ∀ i, α i ≤ 1 := by
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  by_cases hi : i ∈ α.support
  · exact h i hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le 1

/-- Every `completeHomogSeries n` is a symmetric function. -/
theorem completeHomogSeries_isSymmetricFunction {R : Type*} [CommSemiring R] (n : ℕ) :
    IsSymmetricFunction (completeHomogSeries (R := R) n) := by
  refine ⟨⟨n, fun α hα ↦ ?_⟩, fun σ _ ↦ ?_⟩
  · rw [coeff_completeHomogSeries] at hα
    split_ifs at hα with h
    · exact h.le
    · exact absurd rfl hα
  · refine MvPowerSeries.ext fun α ↦ ?_
    rw [coeff_rename_perm, coeff_completeHomogSeries, coeff_completeHomogSeries,
      Finsupp.sum_equivMapDomain]

/-- Every `elemSymmSeries n` is a symmetric function. -/
theorem elemSymmSeries_isSymmetricFunction {R : Type*} [CommSemiring R] (n : ℕ) :
    IsSymmetricFunction (elemSymmSeries (R := R) n) := by
  refine ⟨⟨n, fun α hα ↦ ?_⟩, fun σ _ ↦ ?_⟩
  · rw [coeff_elemSymmSeries] at hα
    split_ifs at hα with h
    · exact h.2.le
    · exact absurd rfl hα
  · refine MvPowerSeries.ext fun α ↦ ?_
    rw [coeff_rename_perm, coeff_elemSymmSeries, coeff_elemSymmSeries,
      Finsupp.sum_equivMapDomain]
    have hiff : ((∀ i ∈ (α.equivMapDomain σ.symm).support, (α.equivMapDomain σ.symm) i ≤ 1) ∧
          (α.sum fun _ m ↦ m) = n) ↔
        ((∀ i ∈ α.support, α i ≤ 1) ∧ (α.sum fun _ m ↦ m) = n) := by
      rw [forall_mem_support_le_one_iff, forall_mem_support_le_one_iff]
      simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by simpa using h1 (σ.symm i), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 (σ i), h2⟩⟩
    simp only [hiff]

/-! #### Single-row example (Example 3.1 (a)) -/

/-- For any single-row skew shape `outer / inner` (`inner ≤ outer`, all skew cells in row `r`),
`g̃_{λ/μ}(x; t)` equals the complete homogeneous symmetric function `h_{|λ| - |μ|}(x)`. -/
theorem refinedDualGrothendieck_of_singleRow {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (r : ℕ) (hrow : ∀ c ∈ outer.cells \ inner.cells, c.1 = r) :
    refinedDualGrothendieck inner outer = completeHomogSeries (outer.card - inner.card) := by
  set n := outer.card - inner.card
  set j₀ := inner.rowLen r
  set j₁ := outer.rowLen r
  have hsdiff : outer.cells \ inner.cells = {r} ×ˢ Finset.Ico j₀ j₁ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
    constructor
    · intro h
      have hir : i = r := hrow (i, j) h
      subst hir
      exact ⟨rfl, mem_sdiff_iff_rowLen.mp h⟩
    · rintro ⟨rfl, h⟩
      exact mem_sdiff_iff_rowLen.mpr h
  have hncard : j₁ - j₀ = n := by
    have hcard := congrArg Finset.card hsdiff
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle), Finset.card_product,
      Finset.card_singleton, one_mul, Nat.card_Ico] at hcard
    exact hcard.symm
  have hceq_zero : ∀ T : SkewReversePlanePartition inner outer, T.ceq = 0 := fun T ↦ by
    rw [T.ceq_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [SkewReversePlanePartition.mem_redundantCells] at hc
    have h1 := hrow c hc.1
    have h2 := hrow (c.1 + 1, c.2) hc.2.1
    dsimp only at h2
    omega
  refine MvPowerSeries.ext fun α ↦ ?_
  rw [coeff_refinedDualGrothendieck, coeff_completeHomogSeries]
  by_cases hsum : (α.sum fun _ m ↦ m) = n
  · simp only [hsum, ↓reduceIte]
    let w : List ℕ := α.toMultiset.sort (· ≤ ·)
    have hw_len : w.length = n := by
      rw [Multiset.length_sort, Finsupp.card_toMultiset]; exact hsum
    have hw_sorted : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    let T₀ : SkewReversePlanePartition inner outer :=
      { entry := fun i j ↦ if i = r ∧ j₀ ≤ j ∧ j < j₁ then w.getD (j - j₀) 0 else 0
        le := hle
        row_weak' := fun {i c₁ c₂} hc h₁ h₂ ↦ by
          have hc₂ : (i, c₂) ∈ outer.cells \ inner.cells :=
            Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem le_rfl hc.le hin)⟩
          have hc₁ : (i, c₁) ∈ outer.cells \ inner.cells :=
            Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hc.le h₂, h₁⟩
          rw [hsdiff, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hc₁ hc₂
          rcases hc₁ with ⟨hir, h1a, h1b⟩
          rcases hc₂ with ⟨_, h2a, h2b⟩
          subst hir
          simp only [h1a, h1b, h2a, h2b, and_self, ↓reduceIte]
          have hi₁ : c₁ - j₀ < w.length := by omega
          have hi₂ : c₂ - j₀ < w.length := by omega
          rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]
          exact List.pairwise_iff_getElem.mp hw_sorted _ _ hi₁ hi₂ (by omega)
        col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
          have hr₁ := hrow (i₁, j) (Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩)
          have hr₂ := hrow (i₂, j)
            (Finset.mem_sdiff.mpr ⟨h₂, fun hin ↦ h₁ (inner.up_left_mem hi.le le_rfl hin)⟩)
          dsimp only at hr₁ hr₂; omega
        zeros_inner' := fun {i j} hin ↦ by
          have hnot : ¬ (i = r ∧ j₀ ≤ j ∧ j < j₁) := fun h ↦
            (Finset.mem_sdiff.mp (hsdiff.symm ▸ Finset.mem_product.mpr
              ⟨Finset.mem_singleton.mpr h.1, Finset.mem_Ico.mpr h.2⟩)).2 hin
          simp only [hnot, ↓reduceIte]
        zeros' := fun {i j} hout ↦ by
          have hnot : ¬ (i = r ∧ j₀ ≤ j ∧ j < j₁) := fun h ↦
            hout (Finset.mem_sdiff.mp (hsdiff.symm ▸ Finset.mem_product.mpr
              ⟨Finset.mem_singleton.mpr h.1, Finset.mem_Ico.mpr h.2⟩)).1
          simp only [hnot, ↓reduceIte] }
    have hT_ircont : ∀ T : SkewReversePlanePartition inner outer,
        ((List.range n).map fun t ↦ T r (j₀ + t) : Multiset ℕ) = T.ircont.toMultiset := fun T ↦ by
      have hpairs : T.colLetterPairs = (Finset.range n).image fun t ↦ (j₀ + t, T r (j₀ + t)) := by
        ext ⟨j, k⟩
        simp only [SkewReversePlanePartition.mem_colLetterPairs, Finset.mem_image,
          Finset.mem_range, hsdiff, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico,
          Prod.mk.injEq]
        exact ⟨fun ⟨i, ⟨hir, hj₀, hj₁⟩, hTk⟩ ↦
            ⟨j - j₀, by omega, by omega, by rw [Nat.add_sub_of_le hj₀, ← hir, hTk]⟩,
          fun ⟨t, ht, hjt, hTk⟩ ↦ ⟨r, ⟨rfl, by omega, by omega⟩, hjt ▸ hTk⟩⟩
      have hinj : Set.InjOn (fun t ↦ (j₀ + t, T r (j₀ + t))) (Finset.range n : Set ℕ) :=
        fun _ _ _ _ h ↦ Nat.add_left_cancel (Prod.mk.inj h).1
      rw [T.ircont_def, Multiset.toFinsupp_toMultiset, hpairs, Finset.image_val_of_injOn hinj,
        Multiset.map_map]
      rfl
    have hT₀_ircont : T₀.ircont = α := by
      have hm := hT_ircont T₀
      have hlist : (List.range n).map (fun t ↦ T₀ r (j₀ + t)) = w := by
        refine List.ext_getElem (by simp [hw_len]) fun t _ ht₂ ↦ ?_
        rw [List.getElem_map, List.getElem_range]
        have hc : r = r ∧ j₀ ≤ j₀ + t ∧ j₀ + t < j₁ := ⟨rfl, Nat.le_add_right _ _, by omega⟩
        change (if r = r ∧ j₀ ≤ j₀ + t ∧ j₀ + t < j₁ then w.getD (j₀ + t - j₀) 0 else 0) = w[t]
        simp only [hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ ht₂]
      rw [hlist, Multiset.sort_eq] at hm
      ext k
      rw [← Finsupp.count_toMultiset, ← Finsupp.count_toMultiset, hm]
    have huniq : ∀ T : {T : SkewReversePlanePartition inner outer // T.ircont = α},
        T = ⟨T₀, hT₀_ircont⟩ := fun ⟨T, hT⟩ ↦ by
      refine Subtype.ext (SkewReversePlanePartition.ext fun i j ↦ ?_)
      by_cases hc : (i, j) ∈ outer.cells \ inner.cells
      · rw [hsdiff, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hc
        obtain ⟨hir, hj₀, hj₁⟩ := hc
        subst hir
        let l := (List.range n).map fun t ↦ T i (j₀ + t)
        have hl_sorted : l.Pairwise (· ≤ ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [l, List.length_map, List.length_range] at ha hb
          simp only [l, List.getElem_map, List.getElem_range]
          have hmem : (i, j₀ + b) ∈ outer.cells \ inner.cells := by
            rw [hsdiff, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
            exact ⟨rfl, by omega, by omega⟩
          exact T.row_weak (by omega) (Finset.mem_sdiff.mp hmem).1
        have hl_perm : l.Perm w := by
          rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← hT]
          exact hT_ircont T
        have hl_eq : l = w := hl_perm.eq_of_pairwise' hl_sorted hw_sorted
        have hlt : j - j₀ < l.length := by simp [l]; omega
        have hget := congrArg (fun xs : List ℕ ↦ xs.getD (j - j₀) 0) hl_eq
        simp only [l, List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range,
          Nat.add_sub_of_le hj₀] at hget
        change T i j = if i = i ∧ j₀ ≤ j ∧ j < j₁ then w.getD (j - j₀) 0 else 0
        simp only [hj₀, hj₁, and_self, ↓reduceIte, hget]
      · rw [T.zeros_of_notMem_sdiff hc, T₀.zeros_of_notMem_sdiff hc]
    rw [finsum_eq_single _ ⟨T₀, hT₀_ircont⟩ (fun T hne ↦ absurd (huniq T) hne), hceq_zero T₀]
    simp
  · simp only [hsum, ↓reduceIte]
    have hempty : IsEmpty {T : SkewReversePlanePartition inner outer // T.ircont = α} :=
      ⟨fun ⟨T, hT⟩ ↦ hsum (by
        have h := T.sum_ceq_add_sum_ircont
        rw [hceq_zero T, Finsupp.sum_zero_index, zero_add, hT] at h
        exact h)⟩
    exact finsum_of_isEmpty _

/-- For the single-row diagram `(n)` of `n` cells, `g̃_{(n)}(x; t) = h_n(x)`. -/
theorem refinedDualGrothendieck_singleRow (n : ℕ) :
    refinedDualGrothendieck ⊥ (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) =
      completeHomogSeries n := by
  have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ 1 :=
    YoungDiagram.colLen_ofPartition_indiscrete_le_one n
  have hrow : ∀ c ∈ (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).cells \
      (⊥ : YoungDiagram).cells, c.1 = 0 := fun ⟨_, _⟩ hc ↦ by
    rw [YoungDiagram.cells_bot, Finset.sdiff_empty, YoungDiagram.mem_cells] at hc
    exact ((YoungDiagram.mem_iff_of_colLen_le_one hcol).mp hc).1
  have h := refinedDualGrothendieck_of_singleRow bot_le 0 hrow
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card, YoungDiagram.cells_bot]
  rwa [YoungDiagram.card_ofPartition, hbot, Nat.sub_zero] at h

/-! #### Single-column example (Example 3.1 (b)) -/

private lemma card_filter_lt_eq_of_eq_rank {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (h : (S.filter (· < a)).card = (S.filter (· < b)).card) : a = b := by
  have hne : ∀ u v, u ∈ S → u < v → (S.filter (· < u)).card < (S.filter (· < v)).card :=
    fun u v hu huv ↦ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans huv⟩).mpr
        ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩, fun hm ↦ (Finset.mem_filter.mp hm).2.false⟩)
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (hne a b ha hlt).ne
  · exact heq
  · exact absurd h.symm (hne b a hb hgt).ne

private lemma sum_eq_card_support_of_le_one {α : ℕ →₀ ℕ} (h : ∀ i ∈ α.support, α i ≤ 1) :
    (α.sum fun _ m ↦ m) = α.support.card := by
  rw [Finsupp.sum]
  calc
    ∑ i ∈ α.support, α i = ∑ _i ∈ α.support, (1 : ℕ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : α i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hle := h i hi; omega
    _ = α.support.card := by simp

private lemma coeff_rename_val_esymm (m k : ℕ) (β : ℕ →₀ ℕ) :
    (MvPolynomial.rename (Fin.val : Fin m → ℕ) (MvPolynomial.esymm (Fin m) ℤ k)).coeff β =
      if (∀ r ∈ β.support, β r ≤ 1) ∧ (∀ r ∈ β.support, r < m) ∧ (β.sum fun _ c ↦ c) = k then
        1
      else 0 := by
  classical
  rw [MvPolynomial.esymm_eq_sum_monomial, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ t : Finset (Fin m),
      (MvPolynomial.rename (Fin.val : Fin m → ℕ)
        (MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) (1 : ℤ))).coeff β =
      if (∑ i ∈ t, Finsupp.single (i : ℕ) 1) = β then (1 : ℤ) else 0 := fun t ↦ by
    rw [MvPolynomial.rename_monomial, ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
    simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  have hsingle : ∀ (s : Finset (Fin m)) (r : ℕ),
      (∑ j ∈ s, Finsupp.single (j : ℕ) (1 : ℕ)) r = if ∃ i ∈ s, (i : ℕ) = r then 1 else 0 := by
    intro s r
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases har : (a : ℕ) = r
      · have hnot : ¬ ∃ i ∈ s, (i : ℕ) = r := fun ⟨i, his, hi⟩ ↦
          ha (Fin.ext (hi.trans har.symm) ▸ his)
        simp only [har, hnot, ↓reduceIte, add_zero, Finset.mem_insert, exists_eq_or_imp,
          true_or]
      · simp only [har, ↓reduceIte, zero_add, Finset.mem_insert, exists_eq_or_imp, false_or]
  split_ifs with hcond
  · obtain ⟨hle, hlt, hsum⟩ := hcond
    let t₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) ∈ β.support
    have ht₀_eq : ∑ i ∈ t₀, Finsupp.single (i : ℕ) 1 = β := by
      ext r
      rw [hsingle t₀ r]
      by_cases hr : r ∈ β.support
      · have hex : ∃ i ∈ t₀, (i : ℕ) = r :=
          ⟨⟨r, hlt r hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
        simp only [hex, ↓reduceIte]
        have hne : β r ≠ 0 := Finsupp.mem_support_iff.mp hr
        have h1 := hle r hr; omega
      · have hnex : ¬ ∃ i ∈ t₀, (i : ℕ) = r := fun ⟨i, hi, heq⟩ ↦
          hr (heq ▸ (Finset.mem_filter.mp hi).2)
        simp only [hnex, ↓reduceIte, Finsupp.notMem_support_iff.mp hr]
    have ht₀_card : t₀.card = k := by
      have himg : t₀.image (Fin.val : Fin m → ℕ) = β.support := by
        ext r
        simp only [Finset.mem_image, t₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hr ↦ ⟨⟨r, hlt r hr⟩, hr, rfl⟩⟩
      rw [← Finset.card_image_of_injective t₀ Fin.val_injective, himg,
        ← sum_eq_card_support_of_le_one hle, hsum]
    rw [Finset.sum_eq_single t₀]
    · simp only [ht₀_eq, ↓reduceIte]
    · intro t _ hne
      simp only [ite_eq_right_iff]
      intro hEq
      exfalso
      apply hne
      ext i
      have hval := DFunLike.congr_fun (hEq.trans ht₀_eq.symm) i.val
      rw [hsingle t i.val, hsingle t₀ i.val] at hval
      have heq_iff : ∀ s : Finset (Fin m), (∃ j ∈ s, (j : ℕ) = i.val) ↔ i ∈ s := fun s ↦
        ⟨fun ⟨j, hj, h⟩ ↦ Fin.ext h ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
      simp only [heq_iff] at hval
      by_cases hit : i ∈ t <;> by_cases hit₀ : i ∈ t₀ <;> simp_all
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht₀_card⟩) hnot
  · refine Finset.sum_eq_zero fun t ht ↦ ?_
    simp only [ite_eq_right_iff]
    intro hEq
    exfalso
    apply hcond
    rw [Finset.mem_powersetCard] at ht
    have hval : ∀ r, β r = if ∃ i ∈ t, (i : ℕ) = r then 1 else 0 :=
      fun r ↦ by rw [← hEq, hsingle t r]
    have hle : ∀ r ∈ β.support, β r ≤ 1 := fun r _ ↦ by rw [hval r]; split_ifs <;> omega
    have hlt : ∀ r ∈ β.support, r < m := fun r hr ↦ by
      rw [Finsupp.mem_support_iff, hval r] at hr
      split_ifs at hr with hex
      · obtain ⟨i, _, rfl⟩ := hex; exact i.isLt
      · exact absurd rfl hr
    have hsupp : β.support = t.image (Fin.val : Fin m → ℕ) := by
      ext r
      rw [Finsupp.mem_support_iff, hval r, Finset.mem_image]
      split_ifs with hex <;> simp [hex]
    refine ⟨hle, hlt, ?_⟩
    rw [sum_eq_card_support_of_le_one hle, hsupp,
      Finset.card_image_of_injective t Fin.val_injective, ht.2]

/-- Double-coefficient characterization for a single-column straight shape `outer` with
`outer.rowLen 0 ≤ 1`: the `(α, β)`-coefficient of `g̃_{outer}(x; t)` is `1` when both `α` and `β`
are squarefree, `β` is supported on `0, ..., outer.card - 2`, and `|β| + |α| = outer.card`,
and `0` otherwise. -/
theorem coeff_coeff_refinedDualGrothendieck_of_singleCol {outer : YoungDiagram}
    (hcol : outer.rowLen 0 ≤ 1) (α β : ℕ →₀ ℕ) :
    (MvPowerSeries.coeff α (refinedDualGrothendieck ⊥ outer)).coeff β =
      if (∀ x ∈ α.support, α x ≤ 1) ∧ (∀ r ∈ β.support, β r ≤ 1) ∧
          (∀ r ∈ β.support, r < outer.card - 1) ∧
          (β.sum fun _ c ↦ c) + (α.sum fun _ c ↦ c) = outer.card then 1 else 0 := by
  classical
  set n := outer.card
  have hcolLen : outer.colLen 0 = n := (YoungDiagram.card_eq_colLen_of_rowLen_le_one hcol).symm
  have hmem : ∀ i j, (i, j) ∈ outer.cells \ (⊥ : YoungDiagram).cells ↔ i < n ∧ j = 0 :=
    fun i j ↦ by
      rw [YoungDiagram.cells_bot, Finset.sdiff_empty, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_of_rowLen_le_one hcol, hcolLen]
  rw [coeff_coeff_refinedDualGrothendieck]
  have hircont_eq : ∀ (T : SkewReversePlanePartition ⊥ outer) (x : ℕ),
      T.ircont x = if ∃ i < n, T i 0 = x then 1 else 0 := fun T x ↦ by
    rw [T.ircont_apply]
    split_ifs with hex
    · have hfilt : T.colLetterPairs.filter (fun p ↦ p.2 = x) = {(0, x)} := by
        ext ⟨j, y⟩
        simp only [Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨⟨i, hi, _⟩, hy⟩ ↦ ⟨((hmem i j).mp hi).2, hy⟩, fun ⟨hj, hy⟩ ↦ ?_⟩
        obtain ⟨i, hi, hTi⟩ := hex
        exact ⟨⟨i, (hmem i j).mpr ⟨hi, hj⟩, hj ▸ hTi.trans hy.symm⟩, hy⟩
      rw [hfilt, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨j, y⟩ hp hy
      obtain ⟨i, hi, hTi⟩ := SkewReversePlanePartition.mem_colLetterPairs.mp hp
      obtain ⟨hin, rfl⟩ := (hmem i j).mp hi
      exact hex ⟨i, hin, hTi.trans hy⟩
  have hceq_eq : ∀ (T : SkewReversePlanePartition ⊥ outer) (r : ℕ),
      T.ceq r = if r + 1 < n ∧ T r 0 = T (r + 1) 0 then 1 else 0 := fun T r ↦ by
    rw [T.ceq_apply]
    split_ifs with hred
    · have hfilt : T.redundantCells.filter (fun c ↦ c.1 = r) = {(r, 0)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells,
          Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hi₁, _, _⟩, hir⟩ ↦ ⟨hir, ((hmem i j).mp hi₁).2⟩, fun ⟨hir, hj⟩ ↦
          ⟨⟨(hmem i j).mpr ⟨by omega, hj⟩, (hmem (i + 1) j).mpr ⟨by omega, hj⟩,
            by rw [hir, hj]; exact hred.2⟩, hir⟩⟩
      rw [hfilt, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨i, j⟩ hc hi
      rw [SkewReversePlanePartition.mem_redundantCells] at hc
      subst hi
      obtain ⟨_, rfl⟩ := (hmem i j).mp hc.1
      exact hred ⟨((hmem (i + 1) 0).mp hc.2.1).1, hc.2.2⟩
  split_ifs with hcond
  · obtain ⟨hα1, hβ1, hβlt, hsum⟩ := hcond
    have hRcard : β.support.card = β.sum fun _ c ↦ c := (sum_eq_card_support_of_le_one hβ1).symm
    have hScard : α.support.card = α.sum fun _ c ↦ c := (sum_eq_card_support_of_le_one hα1).symm
    let idx : ℕ → ℕ := fun i ↦ ((Finset.range i).filter fun r ↦ r ∉ β.support).card
    have hidx_zero : idx 0 = 0 := by simp [idx]
    have hidx_succ : ∀ i, idx (i + 1) = idx i + if i ∈ β.support then 0 else 1 := fun i ↦ by
      simp only [idx, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hi
      · simp
      · rw [Finset.card_insert_of_notMem (by simp)]
    have hidx_mono : Monotone idx := monotone_nat_of_le_succ fun i ↦ by rw [hidx_succ i]; omega
    have huniq_rank : ∀ (T : SkewReversePlanePartition ⊥ outer),
        T.ircont = α → T.ceq = β →
        ∀ i < n, (α.support.filter (· < T i 0)).card = idx i := fun T hαT hβT i hi ↦ by
      have hmemS : ∀ k < n, T k 0 ∈ α.support := fun k hk ↦ by
        rw [← hαT, Finsupp.mem_support_iff, hircont_eq]
        simp only [show ∃ i < n, T i 0 = T k 0 from ⟨k, hk, rfl⟩, ↓reduceIte, ne_eq,
          one_ne_zero, not_false_eq_true]
      induction i with
      | zero =>
        rw [hidx_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        rw [← hαT, Finsupp.mem_support_iff, hircont_eq] at hx
        split_ifs at hx with hex
        · obtain ⟨k, hk, rfl⟩ := hex
          exact not_lt.mpr (T.col_weak_of_le (Nat.zero_le k)
            (Finset.mem_sdiff.mp ((hmem k 0).mpr ⟨hk, rfl⟩)).1)
        · exact absurd rfl hx
      | succ i ih =>
        have hi' : i < n := by omega
        have hstep := hidx_succ i
        by_cases hiβ : i ∈ β.support
        · simp only [hiβ, ↓reduceIte, add_zero] at hstep
          have heq : T i 0 = T (i + 1) 0 := by
            rw [← hβT, Finsupp.mem_support_iff, hceq_eq] at hiβ
            split_ifs at hiβ with hr
            · exact hr.2
            · exact absurd rfl hiβ
          rw [hstep, ← heq, ih hi']
        · simp only [hiβ, ↓reduceIte] at hstep
          have hne : T i 0 ≠ T (i + 1) 0 := fun heq ↦ hiβ (by
            rw [← hβT, Finsupp.mem_support_iff, hceq_eq]
            simp only [hi, heq, and_self, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true])
          have hlt : T i 0 < T (i + 1) 0 :=
            lt_of_le_of_ne (T.col_weak (Nat.lt_succ_self i)
              (Finset.mem_sdiff.mp ((hmem (i + 1) 0).mpr ⟨hi, rfl⟩)).1) hne
          have hfilt : α.support.filter (· < T (i + 1) 0) =
              insert (T i 0) (α.support.filter (· < T i 0)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hx, hxlt⟩
              have hx' := hx
              rw [← hαT, Finsupp.mem_support_iff, hircont_eq] at hx'
              split_ifs at hx' with hex
              · obtain ⟨k, hk, rfl⟩ := hex
                by_cases hki : k ≤ i
                · rcases (T.col_weak_of_le hki
                      (Finset.mem_sdiff.mp ((hmem i 0).mpr ⟨hi', rfl⟩)).1).eq_or_lt
                    with heq | hlt'
                  · exact Or.inl heq
                  · exact Or.inr ⟨hx, hlt'⟩
                · have hge := T.col_weak_of_le (by omega : i + 1 ≤ k)
                    (Finset.mem_sdiff.mp ((hmem k 0).mpr ⟨hk, rfl⟩)).1
                  omega
              · exact absurd rfl hx'
            · rintro (rfl | ⟨hx, hxlt⟩)
              · exact ⟨hmemS i hi', hlt⟩
              · exact ⟨hx, hxlt.trans hlt⟩
          rw [hfilt, Finset.card_insert_of_notMem (by simp), ih hi', hstep]
    have hsubsingleton : Subsingleton
        {T : SkewReversePlanePartition ⊥ outer // T.ircont = α ∧ T.ceq = β} := by
      refine ⟨fun ⟨T₁, hα₁, hβ₁⟩ ⟨T₂, hα₂, hβ₂⟩ ↦ Subtype.ext (SkewReversePlanePartition.ext ?_)⟩
      intro i j
      by_cases hc : (i, j) ∈ outer.cells \ (⊥ : YoungDiagram).cells
      · obtain ⟨hi, rfl⟩ := (hmem i j).mp hc
        have h1 : T₁ i 0 ∈ α.support := by
          rw [← hα₁, Finsupp.mem_support_iff, hircont_eq]
          simp only [show ∃ k < n, T₁ k 0 = T₁ i 0 from ⟨i, hi, rfl⟩, ↓reduceIte, ne_eq,
            one_ne_zero, not_false_eq_true]
        have h2 : T₂ i 0 ∈ α.support := by
          rw [← hα₂, Finsupp.mem_support_iff, hircont_eq]
          simp only [show ∃ k < n, T₂ k 0 = T₂ i 0 from ⟨i, hi, rfl⟩, ↓reduceIte, ne_eq,
            one_ne_zero, not_false_eq_true]
        exact card_filter_lt_eq_of_eq_rank h1 h2
          ((huniq_rank T₁ hα₁ hβ₁ i hi).trans (huniq_rank T₂ hα₂ hβ₂ i hi).symm)
      · rw [T₁.zeros_of_notMem_sdiff hc, T₂.zeros_of_notMem_sdiff hc]
    have hexists : Nonempty
        {T : SkewReversePlanePartition ⊥ outer // T.ircont = α ∧ T.ceq = β} := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have hα0 : α = 0 := by rw [← Finsupp.support_eq_empty, ← Finset.card_eq_zero]; omega
        have hβ0 : β = 0 := by rw [← Finsupp.support_eq_empty, ← Finset.card_eq_zero]; omega
        let T₀ : SkewReversePlanePartition ⊥ outer :=
          { entry := fun _ _ ↦ 0, le := bot_le, row_weak' := fun _ _ _ ↦ le_rfl,
            col_weak' := fun _ _ _ ↦ le_rfl, zeros_inner' := fun _ ↦ rfl, zeros' := fun _ ↦ rfl }
        refine ⟨⟨T₀, ?_, ?_⟩⟩
        · ext x; rw [hircont_eq, hα0]; simp [hn0]
        · ext r; rw [hceq_eq, hβ0]; simp [hn0]
      · let v : List ℕ := α.support.sort (· ≤ ·)
        have hv_len : v.length = α.support.card := Finset.length_sort _
        have hv_strict : v.Pairwise (· < ·) := (Finset.sortedLT_sort α.support).pairwise
        have hidx_last : idx (n - 1) = α.support.card - 1 := by
          have hpart := Finset.card_filter_add_card_filter_not
            (fun r ↦ r ∈ β.support) (s := Finset.range (n - 1))
          have hfilt : (Finset.range (n - 1)).filter (· ∈ β.support) = β.support := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h ↦ h.2, fun hr ↦ ⟨hβlt r hr, hr⟩⟩
          rw [hfilt, Finset.card_range] at hpart
          change ((Finset.range (n - 1)).filter (fun r ↦ r ∉ β.support)).card = α.support.card - 1
          omega
        have hSpos : 1 ≤ α.support.card := by
          have hle : β.support.card ≤ n - 1 := by
            simpa only [Finset.card_range] using
              Finset.card_le_card (fun r hr ↦ Finset.mem_range.mpr (hβlt r hr))
          omega
        have hidx_lt : ∀ i < n, idx i < v.length := fun i hi ↦ by
          have hle : idx i ≤ idx (n - 1) := hidx_mono (by omega); omega
        let T₀ : SkewReversePlanePartition ⊥ outer :=
          { entry := fun i j ↦ if i < n ∧ j = 0 then v.getD (idx i) 0 else 0
            le := bot_le
            row_weak' := fun {i _ j₂} hj _ h₂ ↦ by
              have := ((hmem i j₂).mp (Finset.mem_sdiff.mpr ⟨h₂, YoungDiagram.notMem_bot _⟩)).2
              omega
            col_weak' := fun {i₁ i₂ j} hi _ h₂ ↦ by
              obtain ⟨hi₂, rfl⟩ :=
                (hmem i₂ j).mp (Finset.mem_sdiff.mpr ⟨h₂, YoungDiagram.notMem_bot _⟩)
              have hi₁ : i₁ < n := hi.trans hi₂
              simp only [hi₁, hi₂, and_self, ↓reduceIte,
                List.getD_eq_getElem _ _ (hidx_lt i₁ hi₁),
                List.getD_eq_getElem _ _ (hidx_lt i₂ hi₂)]
              rcases (hidx_mono hi.le).eq_or_lt with heq | hlt
              · simp [heq]
              · exact (List.pairwise_iff_getElem.mp hv_strict _ _
                  (hidx_lt i₁ hi₁) (hidx_lt i₂ hi₂) hlt).le
            zeros_inner' := fun h ↦ absurd h (YoungDiagram.notMem_bot _)
            zeros' := fun {i j} hout ↦ by
              have hnot : ¬ (i < n ∧ j = 0) := fun h ↦
                hout (Finset.mem_sdiff.mp ((hmem i j).mpr h)).1
              simp only [hnot, ↓reduceIte] }
        have hT₀_val : ∀ i (hi : i < n), T₀ i 0 = v[idx i]'(hidx_lt i hi) := fun i hi ↦ by
          change (if i < n ∧ 0 = 0 then v.getD (idx i) 0 else 0) = _
          simp only [hi, and_self, ↓reduceIte, List.getD_eq_getElem _ _ (hidx_lt i hi)]
        have hT₀_ceq : T₀.ceq = β := by
          ext r
          rw [hceq_eq]
          by_cases hr : r + 1 < n
          · have hr0 : r < n := by omega
            rw [hT₀_val r hr0, hT₀_val (r + 1) hr]
            by_cases hrβ : r ∈ β.support
            · have hstep : idx (r + 1) = idx r := by
                simp only [hidx_succ r, hrβ, ↓reduceIte, add_zero]
              have heq : v[idx r]'(hidx_lt r hr0) = v[idx (r + 1)]'(hidx_lt (r + 1) hr) := by
                simp [hstep]
              simp only [hr, heq, and_self, ↓reduceIte]
              have hne : β r ≠ 0 := Finsupp.mem_support_iff.mp hrβ
              have h1 := hβ1 r hrβ; omega
            · have hstep : idx (r + 1) = idx r + 1 := by simp only [hidx_succ r, hrβ, ↓reduceIte]
              have hlt : v[idx r]'(hidx_lt r hr0) < v[idx (r + 1)]'(hidx_lt (r + 1) hr) :=
                List.pairwise_iff_getElem.mp hv_strict _ _ (hidx_lt r hr0) (hidx_lt (r + 1) hr)
                  (by omega)
              simp only [hr, hlt.ne, and_false, ↓reduceIte, Finsupp.notMem_support_iff.mp hrβ]
          · simp only [hr, false_and, ↓reduceIte]
            by_contra hne
            have := hβlt r (Finsupp.mem_support_iff.mpr (Ne.symm hne)); omega
        have hidx_surj : ∀ k < v.length, ∃ i < n, idx i = k := fun k hk ↦ by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · exact ⟨0, hn_pos, hidx_zero⟩
          · have hex : ∃ i ≤ n - 1, k ≤ idx i := ⟨n - 1, le_rfl, by omega⟩
            let i := Nat.find hex
            have hi_spec : i ≤ n - 1 ∧ k ≤ idx i := Nat.find_spec hex
            have hi_pos : 0 < i := by
              by_contra h0; have : i = 0 := by omega
              rw [this, hidx_zero] at hi_spec; omega
            have hprev_lt : idx (i - 1) < k := by
              by_contra hge
              exact Nat.find_min hex (by omega : i - 1 < i) ⟨by omega, not_lt.mp hge⟩
            have hstep := hidx_succ (i - 1)
            rw [Nat.sub_add_cancel hi_pos] at hstep
            split_ifs at hstep
            · omega
            · exact ⟨i, by omega, by omega⟩
        have hT₀_ircont : T₀.ircont = α := by
          ext x
          rw [hircont_eq]
          by_cases hx : x ∈ α.support
          · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
            obtain ⟨i, hin, hik⟩ := hidx_surj k hk
            have hex : ∃ i < n, T₀ i 0 = x := ⟨i, hin, by
              rw [hT₀_val i hin]; simp only [hik]; exact hvk⟩
            simp only [hex, ↓reduceIte]
            have hne : α x ≠ 0 := Finsupp.mem_support_iff.mp hx
            have h1 := hα1 x hx; omega
          · have hnex : ¬ ∃ i < n, T₀ i 0 = x := fun ⟨i, hin, hTi⟩ ↦ by
              rw [hT₀_val i hin] at hTi
              exact hx ((Finset.mem_sort (· ≤ ·)).mp (hTi ▸ List.getElem_mem (hidx_lt i hin)))
            simp only [hnex, ↓reduceIte, Finsupp.notMem_support_iff.mp hx]
        exact ⟨⟨T₀, hT₀_ircont, hT₀_ceq⟩⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hsubsingleton, hexists⟩, Nat.cast_one]
  · have hempty : IsEmpty
        {T : SkewReversePlanePartition ⊥ outer // T.ircont = α ∧ T.ceq = β} := by
      refine ⟨fun ⟨T, hαT, hβT⟩ ↦ hcond ?_⟩
      have hα1 : ∀ x ∈ α.support, α x ≤ 1 := fun x _ ↦ by
        rw [← hαT, hircont_eq]; split_ifs <;> omega
      have hβ1 : ∀ r ∈ β.support, β r ≤ 1 := fun r _ ↦ by
        rw [← hβT, hceq_eq]; split_ifs <;> omega
      have hβlt : ∀ r ∈ β.support, r < n - 1 := fun r hr ↦ by
        rw [← hβT, Finsupp.mem_support_iff, hceq_eq] at hr
        split_ifs at hr with h
        · omega
        · exact absurd rfl hr
      have hsum := T.sum_ceq_add_sum_ircont
      have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card, YoungDiagram.cells_bot]
      rw [hαT, hβT, hbot, Nat.sub_zero] at hsum
      exact ⟨hα1, hβ1, hβlt, hsum⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- For any single-column straight shape `outer` of `n` cells (`outer.rowLen 0 ≤ 1`,
`outer.card = n`),
`g̃_{outer}(x; t) = ∑_{k=0}^{n} e_k(t_0, ..., t_{n-2}) e_{n-k}(x_0, x_1, ...)`. -/
theorem refinedDualGrothendieck_of_singleCol {outer : YoungDiagram} {n : ℕ}
    (hcol : outer.rowLen 0 ≤ 1) (hcard : outer.card = n) :
    refinedDualGrothendieck ⊥ outer =
      ∑ k ∈ Finset.range (n + 1),
        MvPowerSeries.C
            (MvPolynomial.rename (Fin.val : Fin (n - 1) → ℕ)
              (MvPolynomial.esymm (Fin (n - 1)) ℤ k)) *
          elemSymmSeries (n - k) := by
  classical
  refine MvPowerSeries.ext fun α ↦ ?_
  rw [map_sum]
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  rw [coeff_coeff_refinedDualGrothendieck_of_singleCol hcol α β, hcard, MvPolynomial.coeff_sum]
  have hterm : ∀ k : ℕ,
      (MvPowerSeries.coeff α
        (MvPowerSeries.C
            (MvPolynomial.rename (Fin.val : Fin (n - 1) → ℕ)
              (MvPolynomial.esymm (Fin (n - 1)) ℤ k)) *
          elemSymmSeries (n - k))).coeff β =
      if (∀ x ∈ α.support, α x ≤ 1) ∧ (∀ r ∈ β.support, β r ≤ 1) ∧
          (∀ r ∈ β.support, r < n - 1) ∧ (β.sum fun _ c ↦ c) = k ∧
          (α.sum fun _ c ↦ c) = n - k then 1 else 0 := fun k ↦ by
    rw [MvPowerSeries.coeff_C_mul, coeff_elemSymmSeries]
    by_cases hα : (∀ i ∈ α.support, α i ≤ 1) ∧ (α.sum fun _ m ↦ m) = n - k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h, mul_one, coeff_rename_val_esymm]
      by_cases hβ : (∀ r ∈ β.support, β r ≤ 1) ∧ (∀ r ∈ β.support, r < n - 1) ∧
          (β.sum fun _ c ↦ c) = k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα.1, hβ.1, hβ.2.1, hβ.2.2, hα.2⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ,
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩ hβ]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα, mul_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.2.2.2⟩ hα).symm
  simp_rw [hterm]
  split_ifs with hcond
  · obtain ⟨hα1, hβ1, hβlt, hsum⟩ := hcond
    let k₀ := β.sum fun _ c ↦ c
    have hk₀_mem : k₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    symm
    rw [Finset.sum_eq_single k₀]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα1, hβ1, hβlt, rfl, by omega⟩ h
    · intro k _ hk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.1.symm hk
    · intro hnot
      exact absurd hk₀_mem hnot
  · symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1, by omega⟩ hcond

/-- For the single-column diagram `(1^n)` of `n` cells,
`g̃_{(1^n)}(x; t) = ∑_{k=0}^{n} e_k(t_0, ..., t_{n-2}) e_{n-k}(x_0, x_1, ...)`. -/
theorem refinedDualGrothendieck_singleCol (n : ℕ) :
    refinedDualGrothendieck ⊥ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) =
      ∑ k ∈ Finset.range (n + 1),
        MvPowerSeries.C
            (MvPolynomial.rename (Fin.val : Fin (n - 1) → ℕ)
              (MvPolynomial.esymm (Fin (n - 1)) ℤ k)) *
          elemSymmSeries (n - k) :=
  refinedDualGrothendieck_of_singleCol
    (YoungDiagram.rowLen_ofPartition_ones_le_one n 0) (YoungDiagram.card_ofPartition _)

/-! ### Non-vacuity check on the skew shape `(3, 2, 2) / (1)` -/

private def fig1Inner : YoungDiagram :=
  YoungDiagram.ofRowLens [1] (by decide)

private def fig1Outer : YoungDiagram :=
  YoungDiagram.ofRowLens [3, 2, 2] (by decide)

private lemma mem_fig1Inner (i j : ℕ) : (i, j) ∈ fig1Inner ↔ i = 0 ∧ j = 0 := by
  simp only [fig1Inner, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    simp only [List.getElem_cons_zero] at hj
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, by decide⟩

private lemma mem_fig1Outer (i j : ℕ) :
    (i, j) ∈ fig1Outer ↔ (i = 0 ∧ j < 3) ∨ (i = 1 ∧ j < 2) ∨ (i = 2 ∧ j < 2) := by
  simp only [fig1Outer, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi; omega
    rcases hcases with rfl | rfl | rfl
    · simp only [List.getElem_cons_zero] at hj; exact Or.inl ⟨rfl, hj⟩
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hj
      exact Or.inr (Or.inl ⟨rfl, hj⟩)
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hj
      exact Or.inr (Or.inr ⟨rfl, hj⟩)
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨by decide, by simpa only [List.getElem_cons_zero] using hj⟩
    · exact ⟨by decide, by
        simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using hj⟩
    · exact ⟨by decide, by
        simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using hj⟩

private def fig1TbEntry (i j : ℕ) : ℕ :=
  if i = 0 ∧ (j = 1 ∨ j = 2) then 2
  else if i = 1 ∧ j = 0 then 1
  else if i = 1 ∧ j = 1 then 2
  else if i = 2 ∧ j = 0 then 2
  else if i = 2 ∧ j = 1 then 3
  else 0

private def fig1Tb : SkewReversePlanePartition fig1Inner fig1Outer where
  entry := fig1TbEntry
  le := fun ⟨i, j⟩ h ↦ (mem_fig1Outer i j).mpr (by
    obtain ⟨rfl, rfl⟩ := (mem_fig1Inner i j).mp h; left; omega)
  row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
    rw [mem_fig1Inner] at h₁; rw [mem_fig1Outer] at h₂
    simp only [fig1TbEntry]; split_ifs <;> omega
  col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
    rw [mem_fig1Inner] at h₁; rw [mem_fig1Outer] at h₂
    simp only [fig1TbEntry]; split_ifs <;> omega
  zeros_inner' := fun {i j} h ↦ by
    rw [mem_fig1Inner] at h; simp only [fig1TbEntry]; split_ifs <;> omega
  zeros' := fun {i j} h ↦ by
    rw [mem_fig1Outer] at h; simp only [fig1TbEntry]; split_ifs <;> omega

/-- Non-vacuity witness on `(3, 2, 2) / (1)`: there exists a non-column-strict skew reverse plane
partition (the filling `T_b` of shape `(3, 2, 2) / (1)` with 0-indexed entries `_, 2, 2` / `1, 2` /
`2, 3`) having `ceq 0 = 1`, `ircont 2 = 3`, and strictly positive coefficient in
`refinedDualGrothendieck`. -/
theorem exists_nontrivial_refinedDualGrothendieck_three_two_two :
    ∃ (inner outer : YoungDiagram) (T : SkewReversePlanePartition inner outer),
      inner.card = 1 ∧ outer.card = 7 ∧ T.ceq 0 = 1 ∧ T.ircont 2 = 3 ∧
        0 < (MvPowerSeries.coeff T.ircont (refinedDualGrothendieck inner outer)).coeff T.ceq := by
  have hmem_sdiff : ∀ i j, (i, j) ∈ fig1Outer.cells \ fig1Inner.cells ↔
      (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 1)) ∨ (i = 2 ∧ (j = 0 ∨ j = 1)) := by
    intro i j
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_fig1Outer,
      mem_fig1Inner]
    omega
  refine ⟨fig1Inner, fig1Outer, fig1Tb, by decide, by decide, ?_, ?_, ?_⟩
  · rw [SkewReversePlanePartition.ceq_apply]
    have hfilt : fig1Tb.redundantCells.filter (fun c ↦ c.1 = 0) = {(0, 1)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, SkewReversePlanePartition.mem_redundantCells,
        Finset.mem_singleton, Prod.mk.injEq, hmem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, rfl⟩
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨Or.inl ⟨rfl, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), rfl⟩, rfl⟩
    rw [hfilt, Finset.card_singleton]
  · rw [SkewReversePlanePartition.ircont_apply]
    have hfilt : fig1Tb.colLetterPairs.filter (fun p ↦ p.2 = 2) = {(0, 2), (1, 2), (2, 2)} := by
      ext ⟨j, k⟩
      simp only [Finset.mem_filter, SkewReversePlanePartition.mem_colLetterPairs,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hmem_sdiff]
      constructor
      · rintro ⟨⟨i, hi, hval⟩, rfl⟩
        change fig1TbEntry i j = 2 at hval
        simp only [fig1TbEntry] at hval
        split_ifs at hval <;> omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨2, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩), rfl⟩, rfl⟩
        · exact ⟨⟨0, Or.inl ⟨rfl, Or.inl rfl⟩, rfl⟩, rfl⟩
        · exact ⟨⟨0, Or.inl ⟨rfl, Or.inr rfl⟩, rfl⟩, rfl⟩
    rw [hfilt]
    decide
  · rw [coeff_coeff_refinedDualGrothendieck]
    have hfin : Finite {U : SkewReversePlanePartition fig1Inner fig1Outer //
        U.ircont = fig1Tb.ircont ∧ U.ceq = fig1Tb.ceq} :=
      Finite.of_injective
        (β := {U : SkewReversePlanePartition fig1Inner fig1Outer // U.ircont = fig1Tb.ircont})
        (fun U ↦ ⟨U.1, U.2.1⟩)
        (fun U V h ↦ Subtype.ext (congrArg
          (fun x : {U : SkewReversePlanePartition fig1Inner fig1Outer //
            U.ircont = fig1Tb.ircont} ↦ x.1) h))
    have hpos : 0 < Nat.card {U : SkewReversePlanePartition fig1Inner fig1Outer //
        U.ircont = fig1Tb.ircont ∧ U.ceq = fig1Tb.ceq} :=
      Nat.card_pos_iff.mpr ⟨⟨fig1Tb, rfl, rfl⟩, hfin⟩
    exact Nat.cast_pos.mpr hpos

end Papers.arxiv_1509_03803
