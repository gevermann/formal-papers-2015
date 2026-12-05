module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhowmick, Shachar Lovett,
   "Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds", lipics-ccc-2015-72, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.72. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_72.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees

import PaperLib.Combinatorics.Additive.NonClassicalPolynomial
import PaperLib.Algebra.Polynomial.BooleanCubeSymmetric
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-!
# Tao–Ziegler Normal Form, Depth Bounds, and Classical Translation (Section 2.1)

Formalizes Section 2.1 of Abhishek Bhowmick and Shachar Lovett,
*Nonclassical Polynomials as a Barrier to Polynomial Lower Bounds* (LIPIcs CCC 2015,
doi:10.4230/LIPIcs.CCC.2015.72):

* `hasDepthLt_of_isNonclassicalPolyOfDegLe` and `hasDepthLt_two_self`: depth bounds
  `k ≤ d / (p - 1) + 1` (and `k ≤ d` for `p = 2`).
* `taoZiegler_normal_form_of_hasDepthLt`: Tao–Ziegler normal form with depth truncation `< k`.
* `lemma_2_2`: translating a degree-`d`, depth-`< k` nonclassical polynomial composed with
  `φ : 𝕋_{p,k} → 𝔽_p` into a classical polynomial of degree `≤ (p^k - 1) d` on `{0,1}^n`.
* `totalDegree_ge_of_computes_OR`: classical degree lower bound `n` for computing `OR` on `{0,1}^n`.
-/

namespace Papers.lipics_ccc_2015_72

open Finset
open scoped BigOperators fwdDiff

public section

/-! ### Depth Bounds via Tao–Ziegler Degree Lowering -/

private lemma boolToZMod_apply {m n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolToZMod (m := m) b i = if b i then 1 else 0 := rfl

private lemma isGroupPolynomialOfDegLe_nsmul_pow {p d n : ℕ} [Fact p.Prime]
    {g : (Fin n → ZMod p) → UnitAddCircle} (hg : GroupPolynomial.IsGroupPolynomialOfDegLe d g)
    (m : ℕ) : GroupPolynomial.IsGroupPolynomialOfDegLe (d - m * (p - 1)) ((p ^ m : ℕ) • g) := by
  induction m with
  | zero => simpa using hg
  | succ m ih => rw [pow_succ, mul_nsmul, Nat.succ_mul, ← Nat.sub_sub]; exact ih.nsmul_prime (p :=
    p)

private lemma hasDepthLt_of_mul_ge {p n d k : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf : IsNonclassicalPolyOfDegLe p n d f) (hdk : d ≤ k * (p - 1)) : HasDepthLt p n k f := by
  let g : (Fin n → ZMod p) → UnitAddCircle := fun x ↦ f x - f 0
  have hg : GroupPolynomial.IsGroupPolynomialOfDegLe d g :=
    hf.sub (GroupPolynomial.isGroupPolynomialOfDegLe_const d (f 0))
  have h0 : GroupPolynomial.IsGroupPolynomialOfDegLe 0 ((p ^ k : ℕ) • g) := by
    simpa [Nat.sub_eq_zero_of_le hdk] using isGroupPolynomialOfDegLe_nsmul_pow hg k
  rw [GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff] at h0; rw [hasDepthLt_iff]; intro x
  have hx : (p ^ k : ℕ) • (f (0 + x) - f 0) - (p ^ k : ℕ) • (f 0 - f 0) = 0 := congr_fun (h0 x) 0
  simpa using hx

/-- A nonclassical polynomial of degree at most `d` over `𝔽_p^n` (`p` prime) has depth strictly
less than `d / (p - 1) + 1`. -/
theorem hasDepthLt_of_isNonclassicalPolyOfDegLe {p n d : ℕ} [hp : Fact p.Prime]
    {f : (Fin n → ZMod p) → UnitAddCircle} (hf : IsNonclassicalPolyOfDegLe p n d f) :
    HasDepthLt p n (d / (p - 1) + 1) f := by
  have := Nat.div_add_mod d (p - 1); have := Nat.mod_lt d (Nat.sub_pos_of_lt hp.out.one_lt)
  exact hasDepthLt_of_mul_ge hf (by rw [add_mul, one_mul, mul_comm (d / (p - 1))]; omega)

/-- Over `𝔽_2^n`, a nonclassical polynomial of degree at most `d` has depth strictly less than `d`
(i.e. values relative to `f 0` lie in `2^{-d} ℤ / ℤ`). -/
theorem hasDepthLt_two_self {n d : ℕ} {f : (Fin n → ZMod 2) → UnitAddCircle}
    (hf : IsNonclassicalPolyOfDegLe 2 n d f) : HasDepthLt 2 n d f :=
  @hasDepthLt_of_mul_ge 2 n d d ⟨Nat.prime_two⟩ f hf (by omega)

/-! ### Cartesian-Grid Vanishing and Polynomial Helpers -/

private lemma eq_zero_of_degreeOf_lt_card_of_eval_eq_zero {K : Type*} [Field K] {n : ℕ}
    {S : Fin n → Finset K} {P : MvPolynomial (Fin n) K}
    (hdeg : ∀ i, P.degreeOf i < (S i).card)
    (heval : ∀ x : Fin n → K, (∀ i, x i ∈ S i) → MvPolynomial.eval x P = 0) : P = 0 := by
  classical
  by_contra hP
  obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr hP) fun u ↦ u.sum fun _ e ↦ e
  obtain ⟨y, hy, hne⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P t
    (MvPolynomial.mem_support_iff.mp ht_mem) (by rw [MvPolynomial.totalDegree, ht_max]; rfl) S
    fun i ↦ (MvPolynomial.le_degreeOf_of_mem_support i ht_mem).trans_lt (hdeg i)
  exact hne (heval y hy)

private lemma degreeOf_monomial_le {R σ : Type*} [CommSemiring R] (m : σ →₀ ℕ) (c : R) (i : σ) :
    (MvPolynomial.monomial m c).degreeOf i ≤ m i := by
  classical
  refine MvPolynomial.degreeOf_le_iff.mpr fun s hs ↦ ?_
  rcases eq_or_ne m s with rfl | hne
  · exact le_rfl
  · exact absurd hs (MvPolynomial.notMem_support_iff.mpr (by simp [MvPolynomial.coeff_monomial,
    hne]))

private lemma eval_bind₁_eq {σ τ R : Type*} [CommRing R] (x : τ → R)
    (g : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    MvPolynomial.eval x (MvPolynomial.bind₁ g p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (g i)) p := by
  simp only [← MvPolynomial.coe_aeval_eq_eval]; exact MvPolynomial.aeval_bind₁ x g p

/-! ### Tidor Monomial Expansion for `nonClassicalDeriv` -/

private lemma ofFn_strongSymmLeft {V : Type*} (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V)
    (a : Fin (d - (p + 1)) → V) :
    List.ofFn (MultilinearMap.strongSymmLeft p d hpd x y a) =
      List.replicate p x ++ (y :: List.ofFn a) :=
  List.ext_getElem (by simp; omega) fun i _ _ ↦ by
    rw [List.getElem_ofFn, congr_fun (MultilinearMap.strongSymmLeft_def p d hpd x y a)]
    dsimp only; split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · subst h2; rw [List.getElem_append_right (by simp)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i - p ≠ 0 by omega)
      simp_rw [hk, List.getElem_cons_succ, List.getElem_ofFn]; congr 1; apply Fin.ext; dsimp; omega

private lemma ofFn_strongSymmRight {V : Type*} (p d : ℕ) (hpd : p + 1 ≤ d) (x y : V)
    (a : Fin (d - (p + 1)) → V) :
    List.ofFn (MultilinearMap.strongSymmRight p d hpd x y a) =
      x :: (List.replicate p y ++ List.ofFn a) :=
  List.ext_getElem (by simp; omega) fun i _ _ ↦ by
    rw [List.getElem_ofFn, congr_fun (MultilinearMap.strongSymmRight_def p d hpd x y a)]
    dsimp only; cases i with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ]; split_ifs
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; simp

private def reduceExp {n : ℕ} (p : ℕ) (m : Fin n → ℕ) (i : Fin n) : ℕ :=
  if m i = 0 then 0 else (m i - 1) % (p - 1) + 1

private lemma reduceExp_spec {p n : ℕ} [hp : Fact p.Prime] (m : Fin n → ℕ) (i : Fin n) :
    (reduceExp p m i = 0 → m i = 0) ∧ reduceExp p m i < p ∧ reduceExp p m i ≤ m i ∧
      p - 1 ∣ m i - reduceExp p m i := by
  by_cases hm : m i = 0
  · simp [reduceExp, hm, hp.out.pos]
  · simp only [reduceExp, hm, ↓reduceIte]
    have := Nat.mod_lt (m i - 1) (Nat.sub_pos_of_lt hp.out.one_lt)
    have := Nat.mod_le (m i - 1) (p - 1); have := Nat.div_add_mod (m i - 1) (p - 1)
    exact ⟨by omega, by omega, by omega, ⟨(m i - 1) / (p - 1), by omega⟩⟩

private lemma reduceExp_unique {p n : ℕ} {c m : Fin n → ℕ} (hlt : ∀ i, c i < p)
    (hcond : ∀ i, (c i = 0 → m i = 0) ∧ c i ≤ m i ∧ p - 1 ∣ m i - c i) : c = reduceExp p m := by
  funext i; obtain ⟨hz, _, ⟨q, hq⟩⟩ := hcond i; have := hlt i
  by_cases hm : m i = 0
  · simp [reduceExp, hm]; omega
  · have hc0 : 1 ≤ c i := Nat.pos_of_ne_zero fun h ↦ hm (hz h)
    simp only [reduceExp, hm, ↓reduceIte]
    rw [show m i - 1 = (p - 1) * q + (c i - 1) by omega, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]; omega

private def canonCount (d : ℕ) {n : ℕ} (i₀ : Fin n) (c : Fin n → ℕ) (i : Fin n) : ℕ :=
  if i = i₀ then c i₀ + (d - ∑ j, c j) else c i

private lemma sum_canonCount {d n : ℕ} (i₀ : Fin n) {c : Fin n → ℕ} (hle : ∑ j, c j ≤ d) :
    ∑ i, canonCount d i₀ c i = d := by
  have h1 := (add_sum_erase univ (canonCount d i₀ c) (mem_univ i₀)).symm
  have h2 := add_sum_erase univ c (mem_univ i₀)
  have hcon : ∑ i ∈ univ.erase i₀, canonCount d i₀ c i = ∑ i ∈ univ.erase i₀, c i :=
    sum_congr rfl fun i hi ↦ by simp [canonCount, (mem_erase.mp hi).1]
  rw [hcon, show canonCount d i₀ c i₀ = c i₀ + (d - ∑ j, c j) by simp [canonCount]] at h1; omega

private lemma exists_idx_of_sum_eq {d n : ℕ} {m : Fin n → ℕ} (hm : ∑ i, m i = d) :
    ∃ idx : Fin d → Fin n, ∀ i : Fin n, #{t : Fin d | idx t = i} = m i := by
  let L : List (Fin n) := (List.ofFn fun i : Fin n ↦ List.replicate (m i) i).flatten
  have hlen : L.length = d := by simpa [L, Function.comp_def, Fin.sum_ofFn] using hm
  refine ⟨fun t ↦ L[t.1]'(hlen ▸ t.2), fun i ↦ ?_⟩
  rw [← List.count_ofFn, show List.ofFn (fun t : Fin d ↦ L[t.1]'(hlen ▸ t.2)) = L from
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp, List.count_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.count_replicate, Fin.sum_ofFn]
  rw [sum_eq_single i (fun _ _ hji ↦ by simp [hji]) (by simp)]; simp

private lemma apply_eq_of_card_filter_eq {p d n : ℕ}
    {α : (Fin d → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p} (hα : α.IsSymmetric)
    {idx₁ idx₂ : Fin d → Fin n} (hcard : ∀ i : Fin n, #{t | idx₁ t = i} = #{t | idx₂ t = i}) :
    α (fun t ↦ Pi.single (idx₁ t) (1 : ZMod p)) = α (fun t ↦ Pi.single (idx₂ t) (1 : ZMod p)) := by
  let eF : (Σ i, {t : Fin d // idx₁ t = i}) ≃ (Σ i, {t : Fin d // idx₂ t = i}) :=
    Equiv.sigmaCongrRight fun i ↦ Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hcard i])
  let π : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv idx₂).symm.trans (eF.symm.trans (Equiv.sigmaFiberEquiv idx₁))
  have hπ (t : Fin d) : idx₁ (π t) = idx₂ t := (eF.symm ⟨idx₂ t, ⟨t, rfl⟩⟩).2.2
  rw [show (fun t ↦ Pi.single (idx₂ t) (1 : ZMod p)) =
    (fun t ↦ Pi.single (idx₁ t) (1 : ZMod p)) ∘ π from funext fun t ↦ by dsimp; rw [hπ t],
    hα.apply_comp π]

private lemma apply_eq_canon_of_isStronglySymmetric {p d n : ℕ} [hp : Fact p.Prime]
    {α : (Fin d → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p} (hα : α.IsStronglySymmetric p)
    (i₀ : Fin n) (c : Fin n → ℕ) (idx_c : Fin d → Fin n)
    (hidx_c : ∀ i, #{t | idx_c t = i} = canonCount d i₀ c i) :
    ∀ (E : ℕ) (idx : Fin d → Fin n), c = reduceExp p (fun i ↦ #{t | idx t = i}) →
      1 ≤ #{t | idx t = i₀} → (∑ j ∈ univ.erase i₀, (#{t | idx t = j} - c j)) = E →
      α (fun t ↦ Pi.single (idx t) (1 : ZMod p)) =
        α (fun t ↦ Pi.single (idx_c t) (1 : ZMod p)) := fun E ↦ by
  induction E using Nat.strong_induction_on with | _ E ih =>
    intro idx hc_eq hi₀ hE; let m : Fin n → ℕ := fun i ↦ #{t : Fin d | idx t = i}
    change c = reduceExp p m at hc_eq; change 1 ≤ m i₀ at hi₀
    change ∑ j ∈ univ.erase i₀, (m j - c j) = E at hE
    have hc_m (j : Fin n) : c j ≤ m j := by simpa [hc_eq] using (reduceExp_spec m j).2.2.1
    have hsum_m : ∑ i : Fin n, m i = d := by
      simpa [m, Fintype.card_subtype] using
        (Fintype.card_congr (Equiv.sigmaFiberEquiv idx).symm).symm
    have hp2 : 2 ≤ p := hp.out.two_le
    by_cases hE0 : E = 0
    · subst hE0; refine apply_eq_of_card_filter_eq hα.isSymmetric fun i ↦ ?_; rw [hidx_c i]
      by_cases hi : i = i₀
      · subst hi; have hs1 := add_sum_erase univ m (mem_univ i)
        have hs2 := add_sum_erase univ c (mem_univ i)
        have hcon : ∑ j ∈ univ.erase i, m j = ∑ j ∈ univ.erase i, c j := sum_congr rfl fun j hj ↦
          by have := sum_eq_zero_iff.mp hE j hj; have := hc_m j; omega
        have hsum_c : ∑ j, c j ≤ d := hsum_m ▸ sum_le_sum fun j _ ↦ hc_m j
        rw [hcon] at hs1; simp only [canonCount, ↓reduceIte]; change m i = _; omega
      · have := sum_eq_zero_iff.mp hE i (mem_erase.mpr ⟨hi, mem_univ _⟩)
        have := hc_m i; simp only [canonCount, hi, ↓reduceIte]; change m i = _; omega
    · obtain ⟨i, hi_mem, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hE.symm ▸ hE0)
      have hi_ne : i ≠ i₀ := (mem_erase.mp hi_mem).1
      have hmi_p : p ≤ m i := by
        by_contra hlt; have hne0 : m i ≠ 0 := by have := hc_m i; omega
        have hred : c i = m i := by
          rw [hc_eq]; simp only [reduceExp, hne0, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        omega
      have hpd : p + 1 ≤ d := by
        have := add_sum_erase univ m (mem_univ i)
        have := single_le_sum (fun j _ ↦ Nat.zero_le (m j))
          (mem_erase.mpr ⟨hi_ne.symm, mem_univ i₀⟩); omega
      let m'' : Fin n → ℕ := fun j ↦ if j = i then m i - p else if j = i₀ then m i₀ - 1 else m j
      have hm''_sum : ∑ j, m'' j = d - (p + 1) := by
        have hs : ∑ j, m j = ∑ j, (m'' j + (if j = i then p else 0) + if j = i₀ then 1 else 0) :=
          sum_congr rfl fun j _ ↦ by
            by_cases h1 : j = i <;> by_cases h2 : j = i₀ <;>
              simp [m'', h1, h2, hi_ne, hi_ne.symm] <;> omega
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hsum_m] at hs; omega
      obtain ⟨idx_a, hidx_a⟩ := exists_idx_of_sum_eq hm''_sum
      let idx₁ := MultilinearMap.strongSymmLeft p d hpd i i₀ idx_a
      let idx' := MultilinearMap.strongSymmRight p d hpd i i₀ idx_a
      have hcnt₁ (j : Fin n) : #{t : Fin d | idx₁ t = j} = m j := by
        rw [← List.count_ofFn, ofFn_strongSymmLeft, List.count_append, List.count_cons,
          List.count_replicate, List.count_ofFn, hidx_a j]
        by_cases hji : j = i <;> by_cases hji₀ : j = i₀ <;>
          simp [m'', hji, hji₀, Ne.symm, hi_ne, hi_ne.symm] <;> omega
      have hcnt' (j : Fin n) : #{t : Fin d | idx' t = j} =
          if j = i then m i - (p - 1) else if j = i₀ then m i₀ + (p - 1) else m j := by
        rw [← List.count_ofFn, ofFn_strongSymmRight, List.count_cons, List.count_append,
          List.count_replicate, List.count_ofFn, hidx_a j]
        by_cases hji : j = i <;> by_cases hji₀ : j = i₀ <;>
          simp [m'', hji, hji₀, Ne.symm, hi_ne, hi_ne.symm] <;> omega
      let a : Fin (d - (p + 1)) → (Fin n → ZMod p) := fun r ↦ Pi.single (idx_a r) 1
      have hα_eq : α (fun t ↦ Pi.single (idx t) (1 : ZMod p)) =
          α (fun t ↦ Pi.single (idx' t) (1 : ZMod p)) := by
        rw [apply_eq_of_card_filter_eq hα.isSymmetric fun j ↦ (hcnt₁ j).symm,
          show (fun t ↦ Pi.single (idx₁ t) (1 : ZMod p)) =
            MultilinearMap.strongSymmLeft p d hpd (Pi.single i 1) (Pi.single i₀ 1) a from by
            funext k; dsimp only [idx₁, a]; rw [MultilinearMap.strongSymmLeft_def,
              MultilinearMap.strongSymmLeft_def]; dsimp only; split_ifs <;> rfl,
          hα.2 hpd,
          show MultilinearMap.strongSymmRight p d hpd (Pi.single i (1 : ZMod p))
            (Pi.single i₀ 1) a = fun t ↦ Pi.single (idx' t) 1 from by
            funext k; dsimp only [idx', a]; rw [MultilinearMap.strongSymmRight_def,
              MultilinearMap.strongSymmRight_def]; dsimp only; split_ifs <;> rfl]
      let m' : Fin n → ℕ := fun j ↦ #{t : Fin d | idx' t = j}
      have hc'_eq : c = reduceExp p m' := funext fun j ↦ by
        rw [hc_eq]; by_cases hji : j = i
        · subst hji; have hm'j : m' j = m j - (p - 1) := by simp [m', hcnt' j]
          simp only [reduceExp, hm'j, show m j - (p - 1) ≠ 0 by omega, show m j ≠ 0 by omega,
            ↓reduceIte, show m j - (p - 1) - 1 = (m j - 1) - (p - 1) by omega]
          have := Nat.mod_eq_sub_mod (by omega : p - 1 ≤ m j - 1); omega
        · by_cases hji₀ : j = i₀
          · subst hji₀; have hm'j : m' j = m j + (p - 1) := by simp [m', hcnt' j, hji]
            simp only [reduceExp, hm'j, show m j ≠ 0 by omega, show m j + (p - 1) ≠ 0 by omega,
              ↓reduceIte, show m j + (p - 1) - 1 = (m j - 1) + (p - 1) by omega, Nat.add_mod_right]
          · simp [reduceExp, show m' j = m j by simp [m', hcnt' j, hji, hji₀]]
      have hE' : ∑ j ∈ univ.erase i₀, (m' j - c j) = E - (p - 1) := by
        have hci_le' : c i ≤ m' i := by simpa [hc'_eq] using (reduceExp_spec m' i).2.2.1
        have hm'i : m' i = m i - (p - 1) := by simp [m', hcnt' i]
        have hs : ∑ j ∈ univ.erase i₀, (m j - c j) =
            ∑ j ∈ univ.erase i₀, ((m' j - c j) + if j = i then p - 1 else 0) :=
          sum_congr rfl fun j hj ↦ by
            by_cases hji : j = i
            · subst hji; simp [hm'i]; omega
            · simp [show m' j = m j by simp [m', hcnt' j, hji, (mem_erase.mp hj).1], hji]
        simp only [sum_add_distrib, sum_ite_eq', hi_mem, ↓reduceIte] at hs; rw [hE] at hs; omega
      exact hα_eq.trans (ih (E - (p - 1)) (by omega) idx' hc'_eq
        (by change 1 ≤ m' i₀; simp [m', hcnt' i₀, hi_ne.symm]; omega) hE')

private noncomputable def tidorDen {p d n : ℕ} (c : Fin n → ℕ) : ZMod p :=
  (-1 : ZMod p) ^ ((d - ∑ i, c i) / (p - 1)) * ∏ i : Fin n, ((c i).factorial : ZMod p)

private lemma tidorDen_ne_zero {p d n : ℕ} [hp : Fact p.Prime] {c : Fin n → ℕ}
    (hc : ∀ i, c i < p) : tidorDen (p := p) (d := d) c ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) <| Finset.prod_ne_zero_iff.mpr fun i _ ↦
    by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact mt (Nat.Prime.dvd_factorial hp.out).mp (not_le.mpr (hc i))

private lemma exists_coeff_nonClassicalDeriv {p d n : ℕ} [hp : Fact p.Prime]
    (hd : 1 ≤ d) (α : (Fin d → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p)
    (hα : α.IsStronglySymmetric p) :
    ∃ coeff : (Fin n → ℕ) → ZMod p,
      let S := (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
        fun c ↦ 1 ≤ ∑ i, c i ∧ ∑ i, c i ≤ d ∧ p - 1 ∣ d - ∑ i, c i
      let q : (Fin n → ZMod p) → UnitAddCircle :=
        ∑ c ∈ S, (coeff c).val • MultilinearMap.nonClassicalMonomial p d c
      ∃ hq : GroupPolynomial.IsGroupPolynomialOfDegLe d q,
        α = GroupPolynomial.nonClassicalDeriv p q hq := by
  classical
  let S : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
    fun c ↦ 1 ≤ ∑ i, c i ∧ ∑ i, c i ≤ d ∧ p - 1 ∣ d - ∑ i, c i
  have hpick (c : Fin n → ℕ) (hc : c ∈ S) : ∃ i₀ : Fin n, c i₀ ≠ 0 :=
    let ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt (mem_filter.mp hc).2.1)
    ⟨i₀, hi₀⟩
  let pickI₀ (c : Fin n → ℕ) (hc : c ∈ S) : Fin n := Classical.choose (hpick c hc)
  have hpick_ex (c : Fin n → ℕ) (hc : c ∈ S) : ∃ idx_c : Fin d → Fin n,
      ∀ i, #{t : Fin d | idx_c t = i} = canonCount d (pickI₀ c hc) c i :=
    exists_idx_of_sum_eq (sum_canonCount _ (mem_filter.mp hc).2.2.1)
  let pickIdx (c : Fin n → ℕ) (hc : c ∈ S) : Fin d → Fin n := Classical.choose (hpick_ex c hc)
  let coeff (c : Fin n → ℕ) : ZMod p :=
    if hc : c ∈ S then α (fun t ↦ Pi.single (pickIdx c hc t) 1) * (tidorDen (p := p) (d := d) c)⁻¹
    else 0
  let q : (Fin n → ZMod p) → UnitAddCircle :=
    ∑ c ∈ S, (coeff c).val • MultilinearMap.nonClassicalMonomial p d c
  have hq : GroupPolynomial.IsGroupPolynomialOfDegLe d q :=
    Finset.sum_induction (p := GroupPolynomial.IsGroupPolynomialOfDegLe d)
      _ (fun _ _ ha hb ↦ ha.add hb) (GroupPolynomial.isGroupPolynomialOfDegLe_zero d) fun c hc ↦
      (MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial
        (mem_filter.mp hc).2.2.1).smul _
  refine ⟨coeff, hq,
    Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun (ZMod p) (Fin n)) fun idx ↦ ?_⟩
  simp only [Pi.basisFun_apply]; apply ZMod.toAddCircle_injective p
  rw [GroupPolynomial.toAddCircle_nonClassicalDeriv hq hd _ 0]
  let l : List (Fin n → ZMod p) := List.ofFn fun t : Fin d ↦ Pi.single (idx t) (1 : ZMod p)
  have hlin : TauCeti.fwdDiffList l q 0 =
      ∑ c ∈ S, (coeff c).val •
        TauCeti.fwdDiffList l (MultilinearMap.nonClassicalMonomial p d c) 0 := by
    have hL : GroupPolynomial.fwdDiffListLinearMap ℤ l q =
        ∑ c ∈ S, (coeff c).val • GroupPolynomial.fwdDiffListLinearMap ℤ l
          (MultilinearMap.nonClassicalMonomial p d c) := by
      dsimp only [q]; rw [_root_.map_sum]; exact sum_congr rfl fun c _ ↦ map_nsmul _ _ _
    simpa [GroupPolynomial.fwdDiffListLinearMap_apply] using congrArg (· 0) hL
  let m : Fin n → ℕ := fun i ↦ #{t : Fin d | idx t = i}; let c₀ : Fin n → ℕ := reduceExp p m
  have hm_sum : ∑ i : Fin n, m i = d := by
    simpa [m, Fintype.card_subtype] using (Fintype.card_congr (Equiv.sigmaFiberEquiv idx).symm).symm
  have hc₀_mem : c₀ ∈ S := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (reduceExp_spec m i).2.1,
      ?_, hm_sum ▸ sum_le_sum fun i _ ↦ (reduceExp_spec m i).2.2.1, ?_⟩
    · obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hm_sum]; omega)
      exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        (fun h ↦ hj ((reduceExp_spec m j).1 h)) (sum_eq_zero_iff.mp h0 j (mem_univ _))
    · have hm_add : ∑ i, (m i - c₀ i) + ∑ i, c₀ i = d := by
        rw [← sum_add_distrib, sum_congr rfl fun i _ ↦
          Nat.sub_add_cancel (reduceExp_spec m i).2.2.1, hm_sum]
      rw [show d - ∑ i, c₀ i = ∑ i, (m i - c₀ i) by omega]
      exact Finset.dvd_sum fun i _ ↦ (reduceExp_spec m i).2.2.2
  rw [hlin, sum_eq_single c₀]
  · have hc_le := (mem_filter.mp hc₀_mem).2.2.1; have hc_dvd := (mem_filter.mp hc₀_mem).2.2.2
    have hmc := MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial (p := p) hc_le
    rw [← GroupPolynomial.toAddCircle_nonClassicalDeriv (p := p) hmc hd _ 0,
      MultilinearMap.nonClassicalDeriv_nonClassicalMonomial_basis hd hc_le hc_dvd idx,
      ite_eq_left_of_eq_true _ _ (eq_true fun i ↦
        ⟨(reduceExp_spec m i).1, (reduceExp_spec m i).2.2.1, (reduceExp_spec m i).2.2.2⟩)]
    change ZMod.toAddCircle (α (fun t ↦ Pi.single (idx t) 1)) =
      (coeff c₀).val • ZMod.toAddCircle (tidorDen (p := p) (d := d) c₀)
    have hcoeff_c₀ : coeff c₀ = α (fun t ↦ Pi.single (pickIdx c₀ hc₀_mem t) 1) *
        (tidorDen (p := p) (d := d) c₀)⁻¹ := by dsimp only [coeff]; split_ifs; rfl
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, hcoeff_c₀, mul_assoc,
      inv_mul_cancel₀ (tidorDen_ne_zero (p := p) (d := d) fun i ↦
        mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hc₀_mem).1 i)), mul_one]
    have hnz : 1 ≤ #{t : Fin d | idx t = pickI₀ c₀ hc₀_mem} := by
      have h1 : c₀ (pickI₀ c₀ hc₀_mem) ≠ 0 := Classical.choose_spec (hpick c₀ hc₀_mem)
      have h2 := (reduceExp_spec (p := p) m (pickI₀ c₀ hc₀_mem)).2.2.1
      change c₀ _ ≤ _ at h2; change 1 ≤ m (pickI₀ c₀ hc₀_mem); omega
    rw [apply_eq_canon_of_isStronglySymmetric (p := p) hα (pickI₀ c₀ hc₀_mem) c₀
      (pickIdx c₀ hc₀_mem) (Classical.choose_spec (hpick_ex c₀ hc₀_mem)) _ idx rfl hnz rfl]
  · intro c hc hne
    have hc_le := (mem_filter.mp hc).2.2.1; have hc_dvd := (mem_filter.mp hc).2.2.2
    have hfail : ¬ ∀ i : Fin n, (c i = 0 → m i = 0) ∧ c i ≤ m i ∧ p - 1 ∣ m i - c i := fun h ↦
      hne (reduceExp_unique (fun i ↦
        mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hc).1 i)) h)
    have hzero : GroupPolynomial.nonClassicalDeriv p (MultilinearMap.nonClassicalMonomial p d c)
        (MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial hc_le)
        (fun t ↦ Pi.single (idx t) (1 : ZMod p)) = 0 := by
      rw [MultilinearMap.nonClassicalDeriv_nonClassicalMonomial_basis hd hc_le hc_dvd idx]
      dsimp only; split_ifs with h <;> [exact absurd h hfail; rfl]
    rw [← GroupPolynomial.toAddCircle_nonClassicalDeriv (p := p)
      (MultilinearMap.isGroupPolynomialOfDegLe_nonClassicalMonomial hc_le) hd _ 0, hzero]; simp
  · exact absurd hc₀_mem

/-! ### Tao–Ziegler Normal Form and Depth Truncation -/

private noncomputable def tzTerm (p : ℕ) {n : ℕ} (c : ZMod p) (j : ℕ) (e : Fin n → ℕ)
    (x : Fin n → ZMod p) : UnitAddCircle :=
  ((((c.val : ℝ) * (∏ i : Fin n, ((x i).val : ℝ) ^ e i) / (p : ℝ) ^ (j + 1) : ℝ) : UnitAddCircle))

private def tzFilter (p n d j : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
    (fun e ↦ 1 ≤ ∑ i, e i ∧ ∑ i, e i + (p - 1) * j ≤ d)

private lemma tzFilter_empty_of_lt {p n d j : ℕ} [hp : Fact p.Prime] (hdj : d < j) :
    tzFilter p n d j = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ he ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
    have := Nat.le_mul_of_pos_left j (Nat.sub_pos_of_lt hp.out.one_lt); omega

private lemma tzTerm_eq_nsmul_nonClassicalMonomial {p d n j : ℕ} [hp : Fact p.Prime]
    (c : ZMod p) {e : Fin n → ℕ} (he : ∑ i, e i + (p - 1) * j = d) (x : Fin n → ZMod p) :
    tzTerm p c j e x = c.val • MultilinearMap.nonClassicalMonomial p d e x := by
  have hj : (d - ∑ i, e i) / (p - 1) = j := by
    rw [show d - ∑ i, e i = (p - 1) * j by omega,
      Nat.mul_div_right j (Nat.sub_pos_of_lt hp.out.one_lt)]
  rw [tzTerm, MultilinearMap.nonClassicalMonomial_apply, hj, ← AddCircle.coe_nsmul]
  congr 1; simp only [nsmul_eq_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]; ring

private lemma taoZiegler_normal_form_exists {p n : ℕ} [hp : Fact p.Prime] :
    ∀ (d : ℕ) (f : (Fin n → ZMod p) → UnitAddCircle), IsNonclassicalPolyOfDegLe p n d f →
      ∃ c : ℕ → (Fin n → ℕ) → ZMod p,
        f = fun x ↦ f 0 + ∑ j ∈ Finset.range (d + 1), ∑ e ∈ tzFilter p n d j,
          tzTerm p (c j e) j e x
  | 0, f, hf => by
    refine ⟨fun _ _ ↦ 0, funext fun x ↦ ?_⟩
    have hx :=
      sub_eq_zero.mp (congr_fun (GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff.mp hf x) 0)
    have hempty (j : ℕ) : tzFilter p n 0 j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ he ↦
      by obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2; omega
    simp [hempty, show f x = f 0 by simpa using hx]
  | d + 1, f, hf => by
    obtain ⟨coeff, hq, hα_eq⟩ := exists_coeff_nonClassicalDeriv (Nat.succ_pos d)
      (GroupPolynomial.nonClassicalDeriv p f hf)
      (GroupPolynomial.isStronglySymmetric_nonClassicalDeriv (p := p) f hf)
    let S : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
      fun c ↦ 1 ≤ ∑ i, c i ∧ ∑ i, c i ≤ d + 1 ∧ p - 1 ∣ d + 1 - ∑ i, c i
    let q : (Fin n → ZMod p) → UnitAddCircle :=
      ∑ c ∈ S, (coeff c).val • MultilinearMap.nonClassicalMonomial p (d + 1) c
    have hq0 : q 0 = 0 := by
      simp only [q, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt (Finset.mem_filter.mp he).2.1)
      have hprod : (∏ i : Fin n, (0 : ℝ) ^ e i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow hi₀)
      simp [MultilinearMap.nonClassicalMonomial_apply, hprod]
    have hsub_deg : IsNonclassicalPolyOfDegLe p n d (f - q) := fun hs hlen ↦ by
      let a : Fin (d + 1) → Fin n → ZMod p := fun i ↦ hs[i.1]'(by omega)
      have hof : List.ofFn a = hs :=
        List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by rw [List.getElem_ofFn]
      ext x; rw [← hof]
      have hf_eq := GroupPolynomial.toAddCircle_nonClassicalDeriv (p := p) hf (Nat.succ_pos d) a x
      have hq_eq := GroupPolynomial.toAddCircle_nonClassicalDeriv (p := p) hq (Nat.succ_pos d) a x
      have hL := congr_fun (map_sub (GroupPolynomial.fwdDiffListLinearMap ℤ (List.ofFn a)) f q) x
      change GroupPolynomial.fwdDiffListLinearMap ℤ (List.ofFn a) (f - q) x = 0; rw [hL]
      change TauCeti.fwdDiffList (List.ofFn a) f x - TauCeti.fwdDiffList (List.ofFn a) q x = 0
      rw [← hf_eq, ← hq_eq, congr_arg (fun α ↦ α a) hα_eq, sub_self]
    obtain ⟨c_ih, hc_ih⟩ := taoZiegler_normal_form_exists d (f - q) hsub_deg
    let c : ℕ → (Fin n → ℕ) → ZMod p := fun j e ↦
      if ∑ i, e i + (p - 1) * j = d + 1 then coeff e else c_ih j e
    refine ⟨c, funext fun x ↦ ?_⟩
    have hfqx := congr_fun hc_ih x; simp only [Pi.sub_apply, hq0, sub_zero] at hfqx
    rw [show f x = (f x - q x) + q x by abel, hfqx, add_assoc]; congr 1
    let L (j : ℕ) : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
      (fun e ↦ 1 ≤ ∑ i, e i ∧ ∑ i, e i + (p - 1) * j = d + 1)
    have hsplit (j : ℕ) : ∑ e ∈ tzFilter p n (d + 1) j, tzTerm p (c j e) j e x =
        (∑ e ∈ tzFilter p n d j, tzTerm p (c_ih j e) j e x) +
        ∑ e ∈ L j, tzTerm p (coeff e) j e x := by
      have hunion : tzFilter p n (d + 1) j = tzFilter p n d j ∪ L j := by
        ext e; simp only [tzFilter, L, Finset.mem_union, Finset.mem_filter]; constructor
        · rintro ⟨he, h1, h2⟩; rcases Nat.lt_or_eq_of_le h2 with hlt | heq
          · exact Or.inl ⟨he, h1, Nat.lt_succ_iff.mp hlt⟩
          · exact Or.inr ⟨he, h1, heq⟩
        · rintro (⟨he, h1, h2⟩ | ⟨he, h1, h2⟩)
          · exact ⟨he, h1, h2.trans (Nat.le_succ d)⟩
          · exact ⟨he, h1, h2.le⟩
      have hdisj : Disjoint (tzFilter p n d j) (L j) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      rw [hunion, Finset.sum_union hdisj]; congr 1
      · refine Finset.sum_congr rfl fun e he ↦ by
          have := (Finset.mem_filter.mp he).2.2
          simp [c, show ∑ i, e i + (p - 1) * j ≠ d + 1 by omega]
      · refine Finset.sum_congr rfl fun e he ↦ by simp [c, (Finset.mem_filter.mp he).2.2]
    have hih_ext : ∑ j ∈ Finset.range (d + 1), ∑ e ∈ tzFilter p n d j, tzTerm p (c_ih j e) j e x =
        ∑ j ∈ Finset.range (d + 2), ∑ e ∈ tzFilter p n d j, tzTerm p (c_ih j e) j e x := by
      symm
      rw [Finset.sum_range_succ, tzFilter_empty_of_lt (Nat.lt_succ_self d), sum_empty, add_zero]
    have hq_match : ∑ j ∈ Finset.range (d + 2), ∑ e ∈ L j, tzTerm p (coeff e) j e x = q x := by
      let J : (Fin n → ℕ) → ℕ := fun e ↦ (d + 1 - ∑ i, e i) / (p - 1)
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
      have hmaps : ∀ e ∈ S, J e ∈ Finset.range (d + 2) := fun e _ ↦ by
        rw [Finset.mem_range]; have := Nat.div_le_self (d + 1 - ∑ i, e i) (p - 1); dsimp [J]; omega
      have hfib (j : ℕ) : S.filter (fun e ↦ J e = j) = L j := by
        ext e; simp only [S, L, Finset.mem_filter]; constructor
        · rintro ⟨⟨he, h1, hle, hdvd⟩, hj⟩; dsimp [J] at hj
          have hmul := Nat.div_mul_cancel hdvd; rw [hj, mul_comm] at hmul; exact ⟨he, h1, by omega⟩
        · rintro ⟨he, h1, heq⟩; refine ⟨⟨he, h1, by omega, ⟨j, by omega⟩⟩, ?_⟩
          dsimp [J]; rw [show d + 1 - ∑ i, e i = (p - 1) * j by omega, Nat.mul_div_right j hp1]
      have hsum_L (j : ℕ) : ∑ e ∈ L j, tzTerm p (coeff e) j e x =
          ∑ e ∈ L j, (coeff e).val • MultilinearMap.nonClassicalMonomial p (d + 1) e x :=
        Finset.sum_congr rfl fun e he ↦
          tzTerm_eq_nsmul_nonClassicalMonomial (coeff e) (Finset.mem_filter.mp he).2.2 x
      simp_rw [hsum_L, ← hfib]
      rw [show q x = ∑ e ∈ S, (coeff e).val • MultilinearMap.nonClassicalMonomial p (d + 1) e x by
        simp [q], ← Finset.sum_fiberwise_of_maps_to hmaps]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, ← hih_ext, hq_match]

private lemma coe_natCast_unitAddCircle (m : ℕ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  rw [show (m : ℝ) = m • (1 : ℝ) by simp, AddCircle.coe_nsmul]; simp [AddCircle.coe_period]

private lemma coe_sum_unitAddCircle {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : UnitAddCircle) = ∑ i ∈ s, ((g i : ℝ) : UnitAddCircle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) g s

private lemma tzTerm_nsmul_of_lt {p n j' j : ℕ} [hp : Fact p.Prime] (hj : j' < j)
    (c : ZMod p) (e : Fin n → ℕ) (x : Fin n → ZMod p) : (p ^ j : ℕ) • tzTerm p c j' e x = 0 := by
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [tzTerm, ← AddCircle.coe_nsmul]
  have hval : ((p ^ j : ℕ) • ((c.val : ℝ) * (∏ i, ((x i).val : ℝ) ^ e i) / (p : ℝ) ^ (j' + 1))) =
      ((p ^ (j - (j' + 1)) * c.val * ∏ i, (x i).val ^ e i : ℕ) : ℝ) := by
    rw [nsmul_eq_mul, show p ^ j = p ^ (j - (j' + 1)) * p ^ (j' + 1) by
      rw [← pow_add, Nat.sub_add_cancel hj]]; push_cast; field_simp [pow_ne_zero (j' + 1) hpne]
  rw [hval, coe_natCast_unitAddCircle]

private lemma tzTerm_nsmul_self {p n j : ℕ} [hp : Fact p.Prime]
    (c : ZMod p) (e : Fin n → ℕ) (x : Fin n → ZMod p) :
    (p ^ j : ℕ) • tzTerm p c j e x = ZMod.toAddCircle (c * ∏ i : Fin n, x i ^ e i) := by
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [tzTerm, ← AddCircle.coe_nsmul]
  have hval : ((p ^ j : ℕ) • ((c.val : ℝ) * (∏ i, ((x i).val : ℝ) ^ e i) / (p : ℝ) ^ (j + 1))) =
      (((c.val * ∏ i : Fin n, (x i).val ^ e i : ℕ) : ℝ) / (p : ℝ)) := by
    rw [nsmul_eq_mul, pow_succ]; push_cast; field_simp [pow_ne_zero j hpne, hpne]
  rw [hval, ← ZMod.toAddCircle_natCast (c.val * ∏ i : Fin n, (x i).val ^ e i)]
  congr 1; push_cast; simp

/-- **Tao–Ziegler normal form with depth truncation**: every nonclassical polynomial
`f : 𝔽_p^n → 𝕋` (`p` prime) of degree at most `d` and depth strictly less than `k` has the form
`x ↦ f 0 + ∑_{j < k} ∑_{e} c_{j,e} ∏_i |x_i|^{e_i} / p^{j+1} (mod 1)` over `0 ≤ e_i < p` with
`1 ≤ ∑ e_i` and `∑ e_i + (p - 1) j ≤ d`. -/
theorem taoZiegler_normal_form_of_hasDepthLt {p n d k : ℕ} [hp : Fact p.Prime]
    {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf_deg : IsNonclassicalPolyOfDegLe p n d f) (hf_depth : HasDepthLt p n k f) :
    ∃ c : ℕ → (Fin n → ℕ) → ZMod p,
      f = fun x ↦ f 0 +
        ∑ j ∈ Finset.range k,
          ∑ e ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
            (fun e ↦ 1 ≤ ∑ i, e i ∧ ∑ i, e i + (p - 1) * j ≤ d),
            ((((c j e).val : ℝ) * (∏ i : Fin n, ((x i).val : ℝ) ^ e i) /
              (p : ℝ) ^ (j + 1) : ℝ) : UnitAddCircle) := by
  obtain ⟨c, hc⟩ := taoZiegler_normal_form_exists d f hf_deg
  have htrunc : ∀ (m j : ℕ), m = d - j → k ≤ j → j < d + 1 →
      ∀ e ∈ tzFilter p n d j, c j e = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with | _ m ih =>
      intro j hm hkj hjd e he
      have habove (j' : ℕ) (h1 : j < j') (h2 : j' < d + 1) :
          ∀ e' ∈ tzFilter p n d j', c j' e' = 0 := ih (d - j') (by omega) j' rfl (by omega) h2
      have hpoly (x : Fin n → ZMod p) :
          (∑ e' ∈ tzFilter p n d j, c j e' * ∏ i : Fin n, x i ^ e' i) = 0 := by
        apply ZMod.toAddCircle_injective p; rw [map_sum, map_zero]
        have hdepth_j : (p ^ j : ℕ) • (f x - f 0) = 0 := by
          rw [show p ^ j = p ^ k * p ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hkj],
            mul_nsmul, hasDepthLt_iff.mp hf_depth x, smul_zero]
        have hsum_j : (p ^ j : ℕ) • (f x - f 0) = ∑ j' ∈ Finset.range (d + 1),
            ∑ e' ∈ tzFilter p n d j', (p ^ j : ℕ) • tzTerm p (c j' e') j' e' x := by
          rw [sub_eq_of_eq_add' (congr_fun hc x), smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ smul_sum
        rw [hdepth_j, Finset.sum_eq_single j] at hsum_j
        · rw [hsum_j]; exact Finset.sum_congr rfl fun e' _ ↦ (tzTerm_nsmul_self (c j e') e' x).symm
        · intro j' hj' hne; rw [Finset.mem_range] at hj'
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Finset.sum_eq_zero fun e' _ ↦ tzTerm_nsmul_of_lt hlt (c j' e') e' x
          · exact Finset.sum_eq_zero fun e' he' ↦ by simp [tzTerm, habove j' hgt hj' e' he']
        · exact fun hjn ↦ absurd (Finset.mem_range.mpr hjd) hjn
      let P : MvPolynomial (Fin n) (ZMod p) :=
        ∑ e' ∈ tzFilter p n d j, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e') (c j e')
      have hP_deg (i : Fin n) : P.degreeOf i < (Finset.univ : Finset (ZMod p)).card := by
        rw [Finset.card_univ, ZMod.card]
        refine (MvPolynomial.degreeOf_sum_le _ _ _).trans_lt ((Finset.sup_lt_iff hp.out.pos).mpr ?_)
        exact fun e' he' ↦ (degreeOf_monomial_le _ _ _).trans_lt
          (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he').1 i))
      have hP0 : P = 0 := eq_zero_of_degreeOf_lt_card_of_eval_eq_zero hP_deg fun x _ ↦ by
        rw [← hpoly x]; simp only [P, map_sum, MvPolynomial.eval_monomial]
        refine Finset.sum_congr rfl fun e' _ ↦ congrArg (c j e' * ·) ?_
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
      have hcoeff := congrArg (fun Q : MvPolynomial (Fin n) (ZMod p) ↦
        Q.coeff (Finsupp.equivFunOnFinite.symm e)) hP0
      rw [MvPolynomial.coeff_sum, show (0 : MvPolynomial (Fin n) (ZMod p)).coeff _ = 0 from rfl,
        Finset.sum_eq_single e] at hcoeff
      · simpa using hcoeff
      · intro e' _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · exact fun hen ↦ absurd he hen
  refine ⟨c, funext fun x ↦ ?_⟩; rw [congr_fun hc x]; congr 1
  change ∑ j ∈ Finset.range (d + 1), ∑ e ∈ tzFilter p n d j, tzTerm p (c j e) j e x =
    ∑ j ∈ Finset.range k, ∑ e ∈ tzFilter p n d j, tzTerm p (c j e) j e x
  by_cases hkd : k ≤ d + 1
  · rw [← Finset.sum_sdiff (Finset.range_mono hkd), Finset.sum_eq_zero fun j hj ↦
      Finset.sum_eq_zero fun e he ↦ by
        have hj' := Finset.mem_sdiff.mp hj
        simp [tzTerm, htrunc (d - j) j rfl
          (Nat.not_lt.mp (mt Finset.mem_range.mpr hj'.2)) (Finset.mem_range.mp hj'.1) e he],
      zero_add]
  · have hzero : ∑ j ∈ Finset.range k \ Finset.range (d + 1),
        ∑ e ∈ tzFilter p n d j, tzTerm p (c j e) j e x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun e he ↦ by
        have hdj : d < j := Nat.lt_of_succ_le
          (Nat.not_lt.mp (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hj).2))
        rw [tzFilter_empty_of_lt hdj] at he; simp at he
    rw [← Finset.sum_sdiff (Finset.range_mono (Nat.le_of_not_ge hkd)), hzero, zero_add]

/-! ### Classical Polynomial Translation on the Boolean Cube (Lemma 2.2) -/

private lemma mod_prime_pow_eq_sum_digits {p : ℕ} (hp : 1 < p) :
    ∀ k w : ℕ, w % p ^ k = ∑ j ∈ Finset.range k, ((w / p ^ j) % p) * p ^ j
  | 0, w => by rw [pow_zero, Nat.mod_one, Finset.range_zero, Finset.sum_empty]
  | k + 1, w => by
    have hp_pos : 0 < p := Nat.zero_lt_of_lt hp
    have hdiv : w = (w / p / p ^ k) * p ^ (k + 1) + (p * ((w / p) % p ^ k) + w % p) := by
      have := Nat.div_add_mod w p; have :=
        Nat.div_add_mod (w / p) (p ^ k); rw [pow_succ']; nlinarith
    have hlt : p * ((w / p) % p ^ k) + w % p < p ^ (k + 1) := by
      have := Nat.mod_lt (w / p) (pow_pos hp_pos k)
      have := Nat.mod_lt w hp_pos; rw [pow_succ']; nlinarith
    have hmod : w % p ^ (k + 1) = p * ((w / p) % p ^ k) + w % p := by
      conv_lhs => rw [hdiv]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hmod, mod_prime_pow_eq_sum_digits hp k (w / p), Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one, Nat.div_div_eq_div_mul, pow_succ']
    exact congrArg (· + w % p) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma geom_sum_mul_prime_sub_one (p k : ℕ) :
    (p - 1) * ∑ j ∈ Finset.range k, p ^ j = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    by_cases hp0 : p = 0
    · subst hp0; cases k <;> simp
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
      zify [hp1, hpk1, Nat.mul_pos hp1 hpk1]; ring

private lemma degreeOf_one_sub_X_sub_C_pow {K : Type*} [CommRing K] {k : ℕ}
    (j j' : Fin k) (c : K) (m : ℕ) :
    (1 - (MvPolynomial.X j' - MvPolynomial.C c) ^ m).degreeOf j ≤ if j = j' then m else 0 := by
  classical
  have hX : (MvPolynomial.X j' : MvPolynomial (Fin k) K).degreeOf j ≤ if j = j' then 1 else 0 := by
    rw [MvPolynomial.X]
    exact (degreeOf_monomial_le (Finsupp.single j' 1) (1 : K) j).trans
      (by simp [Finsupp.single_apply, eq_comm])
  have hlin : (MvPolynomial.X j' - MvPolynomial.C c).degreeOf j ≤ if j = j' then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans <| max_le hX (by simp [MvPolynomial.degreeOf_C])
  have hpow : ((MvPolynomial.X j' - MvPolynomial.C c) ^ m).degreeOf j ≤
      if j = j' then m else 0 := (MvPolynomial.degreeOf_pow_le _ _ _).trans <| by
    split_ifs with h
    · simpa [h] using Nat.mul_le_mul_left m hlin
    · simp only [h, ↓reduceIte, nonpos_iff_eq_zero] at hlin ⊢; simp [hlin]
  exact (MvPolynomial.degreeOf_sub_le _ _ _).trans
    (by rw [MvPolynomial.degreeOf_one]; exact max_le (Nat.zero_le _) hpow)

private lemma prod_monomial_boolToZMod {p n : ℕ} [hp : Fact p.Prime]
    (e : Fin n → ℕ) (b : Fin n → Bool) :
    (∏ i : Fin n, ((boolToZMod (m := p) b i).val : ℕ) ^ e i) =
      if ∀ i ∈ Finset.univ.filter (fun i ↦ e i ≠ 0), b i = true then 1 else 0 := by
  have h1val : (1 : ZMod p).val = 1 := @ZMod.val_one p ⟨hp.out.one_lt⟩
  split_ifs with hb
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hei : e i = 0
    · simp [hei]
    · simp [boolToZMod_apply, hb i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩), h1val]
  · push Not at hb; obtain ⟨i, hi, hbi⟩ := hb
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [boolToZMod_apply, Bool.eq_false_iff.mpr hbi, ZMod.val_zero,
        (Finset.mem_filter.mp hi).2])

private lemma countP_flatMap {α β : Type*} (q : β → Bool) (l : List α) (f : α → List β) :
    (l.flatMap f).countP q = (l.map fun a ↦ (f a).countP q).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, List.countP_append, ih]

private lemma sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

/-- **Lemma 2.2**: any nonclassical polynomial `f : 𝔽_p^n → 𝕋` of degree at most `d` and depth
`< k` with `f 0 ∈ 𝕋_{p,k}`, composed with an arbitrary map `φ : 𝕋_{p,k} → 𝔽_p`, agrees on the
Boolean cube `{0,1}^n` with a classical polynomial `g ∈ 𝔽_p[x₁,…,xₙ]` of total degree at most
`(p^k - 1) d`. -/
theorem lemma_2_2 {p n d k : ℕ} [hp : Fact p.Prime]
    {f : (Fin n → ZMod p) → UnitAddCircle}
    (hf_deg : IsNonclassicalPolyOfDegLe p n d f) (hf_depth : HasDepthLt p n k f)
    (hf0 : f 0 ∈ torusSubgroup p k) (φ : torusSubgroup p k → ZMod p) :
    ∃ g : MvPolynomial (Fin n) (ZMod p),
      g.totalDegree ≤ (p ^ k - 1) * d ∧
      ∀ b : Fin n → Bool,
        MvPolynomial.eval (boolToZMod b) g =
          φ ⟨f (boolToZMod b), mem_torusSubgroup_of_hasDepthLt hf_depth hf0 (boolToZMod b)⟩ := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨MvPolynomial.C (φ ⟨0, (torusSubgroup p 0).zero_mem⟩), by simp, fun b ↦ ?_⟩
    have hfb : f (boolToZMod b) = 0 := by
      have hmem := mem_torusSubgroup_of_hasDepthLt hf_depth hf0 (boolToZMod b)
      rwa [mem_torusSubgroup_iff, pow_zero, one_nsmul] at hmem
    simp only [MvPolynomial.eval_C]; exact congrArg φ (Subtype.ext hfb.symm)
  obtain ⟨c, hc⟩ := taoZiegler_normal_form_of_hasDepthLt hf_deg hf_depth
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  obtain ⟨z₀, hz₀⟩ := GroupPolynomial.exists_zmod_toAddCircle_eq_of_nsmul_eq_zero
    (mem_torusSubgroup_iff.mp hf0)
  let a₀ : ℕ := z₀.val
  have hf0_eq : f 0 = (((a₀ : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle) := by
    rw [← hz₀, ← ZMod.natCast_zmod_val z₀, ZMod.toAddCircle_natCast]; push_cast; rfl
  let supp : (Fin n → ℕ) → Finset (Fin n) := fun e ↦ Finset.univ.filter (fun i ↦ e i ≠ 0)
  let L : List (Finset (Fin n)) := List.replicate a₀ ∅ ++ (Finset.range k).toList.flatMap fun j ↦
    (tzFilter p n d j).toList.flatMap fun e ↦
      List.replicate (p ^ (k - (j + 1)) * (c j e).val) (supp e)
  let t : ℕ := L.length; let S : Fin t → Finset (Fin n) := fun u ↦ L[u.1]
  have hS_deg (u : Fin t) : (S u).card ≤ d := by
    have hmem : S u ∈ L := List.getElem_mem u.2
    simp only [L, List.mem_append, List.mem_replicate, List.mem_flatMap, Finset.mem_toList] at hmem
    rcases hmem with ⟨_, hsu⟩ | ⟨j, _, e, he, _, hsu⟩
    · simp [hsu]
    · rw [hsu]
      calc (supp e).card = ∑ _i ∈ supp e, 1 := by simp
        _ ≤ ∑ i ∈ supp e, e i := Finset.sum_le_sum fun _ hi ↦
            Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, e i := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        _ ≤ d := by have := (Finset.mem_filter.mp he).2.2; omega
  let mEval (b : Fin n → Bool) : Fin t → Bool := fun u ↦ decide (∀ i ∈ S u, b i = true)
  let w (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun u : Fin t ↦ mEval b u = true).card
  have hw_eq (b : Fin n → Bool) :
      w b = a₀ + ∑ j ∈ Finset.range k, ∑ e ∈ tzFilter p n d j,
        p ^ (k - (j + 1)) * (c j e).val *
          (∏ i : Fin n, ((boolToZMod (m := p) b i).val : ℕ) ^ e i) := by
    let pred : Finset (Fin n) → Bool := fun s ↦ decide (∀ i ∈ s, b i = true)
    have hcount : w b = L.countP pred := by
      have h2 : w b = (List.ofFn (fun u : Fin t ↦ pred (S u))).countP (· == true) := by
        rw [List.countP_ofFn]; rfl
      have hof : List.ofFn (fun u : Fin t ↦ pred (S u)) = L.map pred :=
        List.ext_getElem (by simp [t]) fun _ _ _ ↦ by simp [S]
      rw [h2, hof, List.countP_map]; congr 1
    rw [hcount]; simp only [L, List.countP_append, List.countP_replicate, countP_flatMap]
    congr 1
    · simp [pred]
    · rw [← sum_map_toList]; congr 1; apply List.map_congr_left; intro j _
      rw [← sum_map_toList]; congr 1; apply List.map_congr_left; intro e _
      rw [prod_monomial_boolToZMod]; dsimp [pred, supp]; simp only [decide_eq_true_eq]
      split_ifs with h1 <;> simp
  have hf_bool (b : Fin n → Bool) :
      f (boolToZMod b) = (((w b : ℝ) / (p : ℝ) ^ k : ℝ) : UnitAddCircle) := by
    rw [congr_fun hc (boolToZMod b), hf0_eq, hw_eq b]
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hsum_cast :
        ∑ j ∈ Finset.range k, ∑ e ∈ tzFilter p n d j,
          ((((c j e).val : ℝ) * (∏ i : Fin n, ((boolToZMod (m := p) b i).val : ℝ) ^ e i) /
            (p : ℝ) ^ (j + 1) : ℝ) : UnitAddCircle) =
          ((((∑ j ∈ Finset.range k, ∑ e ∈ tzFilter p n d j,
            p ^ (k - (j + 1)) * (c j e).val *
              (∏ i : Fin n, ((boolToZMod (m := p) b i).val : ℕ) ^ e i) : ℕ) : ℝ) /
            (p : ℝ) ^ k : ℝ) : UnitAddCircle) := by
      simp_rw [← coe_sum_unitAddCircle]; congr 1; push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show (p : ℝ) ^ k = (p : ℝ) ^ (k - (j + 1)) * (p : ℝ) ^ (j + 1) by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj)]]
      field_simp [pow_ne_zero (k - (j + 1)) hpne, pow_ne_zero (j + 1) hpne]
    dsimp only [tzFilter] at hsum_cast ⊢
    rw [hsum_cast, ← AddCircle.coe_add]; congr 1; push_cast; rw [add_div]
  let M : Fin t → MvPolynomial (Fin n) (ZMod p) := fun u ↦ ∏ i ∈ S u, MvPolynomial.X i
  have hM_deg (u : Fin t) : (M u).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_X i).le).trans
        (by simpa using hS_deg u)
  have hM_eval (b : Fin n → Bool) (u : Fin t) :
      MvPolynomial.eval (boolToZMod b) (M u) =
        PaperLib.MvPolynomial.boolCubePoint (ZMod p) (mEval b) u := by
    simp only [M, map_prod, MvPolynomial.eval_X]
    by_cases hu : ∀ i ∈ S u, b i = true
    · rw [PaperLib.MvPolynomial.boolCubePoint_true (ZMod p) (mEval b) (decide_eq_true hu)]
      exact Finset.prod_eq_one fun i hi ↦ by simp [boolToZMod_apply, hu i hi]
    · rw [PaperLib.MvPolynomial.boolCubePoint_false (ZMod p) (mEval b) (decide_eq_false hu)]
      push Not at hu; obtain ⟨i, hi, hbi⟩ := hu
      exact Finset.prod_eq_zero hi (by simp [boolToZMod_apply, Bool.eq_false_iff.mpr hbi])
  let R : Fin k → MvPolynomial (Fin n) (ZMod p) :=
    fun j ↦ MvPolynomial.bind₁ M (MvPolynomial.esymm (Fin t) (ZMod p) (p ^ j.1))
  have hR_deg (j : Fin k) : (R j).totalDegree ≤ p ^ j.1 * d := by
    dsimp [R]; rw [MvPolynomial.esymm, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    rw [map_prod]; simp_rw [MvPolynomial.bind₁_X_right]
    exact (MvPolynomial.totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_sum fun u _ ↦ hM_deg u).trans (by simp [(Finset.mem_powersetCard.mp hs).2])
  have hR_eval (b : Fin n → Bool) (j : Fin k) :
      MvPolynomial.eval (boolToZMod b) (R j) = ((((w b / p ^ j.1) % p : ℕ) : ZMod p)) := by
    dsimp [R]; rw [eval_bind₁_eq,
      show (fun u : Fin t ↦ MvPolynomial.eval (boolToZMod b) (M u)) =
        PaperLib.MvPolynomial.boolCubePoint (ZMod p) (mEval b) from funext (hM_eval b),
      PaperLib.MvPolynomial.eval_esymm_prime_pow_boolCubePoint p (mEval b) j.1]
  let uVal : (Fin k → ZMod p) → UnitAddCircle :=
    fun a ↦ ↑(((∑ j : Fin k, (a j).val * p ^ j.1 : ℕ) : ℝ) / (p : ℝ) ^ k)
  have huVal (a : Fin k → ZMod p) : uVal a ∈ torusSubgroup p k := by
    rw [mem_torusSubgroup_iff]; dsimp [uVal]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
    exact coe_natCast_unitAddCircle (∑ j : Fin k, (a j).val * p ^ j.1)
  let ψ : (Fin k → ZMod p) → ZMod p := fun a ↦ φ ⟨uVal a, huVal a⟩
  let Q : MvPolynomial (Fin k) (ZMod p) := ∑ a : Fin k → ZMod p,
    MvPolynomial.C (ψ a) * ∏ j : Fin k, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (p - 1))
  have hQ_eval (a₀ : Fin k → ZMod p) : MvPolynomial.eval a₀ Q = ψ a₀ := by
    dsimp [Q]; rw [map_sum, Finset.sum_eq_single a₀]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
    · intro a _ hne; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hprod : ∏ j' : Fin k, (1 - (a₀ j' - a j') ^ (p - 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j)
          (by rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hj.symm), sub_self])
      simp [hprod]
    · exact fun h ↦ absurd (Finset.mem_univ a₀) h
  have hQ_deg (j : Fin k) : Q.degreeOf j ≤ p - 1 :=
    (MvPolynomial.degreeOf_sum_le _ _ _).trans <| Finset.sup_le fun a _ ↦
      (MvPolynomial.degreeOf_mul_le _ _ _).trans <| by
        rw [MvPolynomial.degreeOf_C, zero_add]
        exact (MvPolynomial.degreeOf_prod_le _ _ _).trans <|
          (Finset.sum_le_sum fun j' _ ↦ degreeOf_one_sub_X_sub_C_pow j j' (a j') (p - 1)).trans
            (by simp)
  refine ⟨MvPolynomial.bind₁ R Q, ?_, fun b ↦ ?_⟩
  · conv_lhs => rw [Q.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [MvPolynomial.bind₁_monomial]
    refine ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add])).trans ?_
    change (∏ j ∈ m.support, R j ^ m j).totalDegree ≤ _
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j ∈ m.support, (R j ^ m j).totalDegree
        ≤ ∑ j ∈ m.support, m j * (R j).totalDegree :=
          Finset.sum_le_sum fun _ _ ↦ MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ j : Fin k, m j * (R j).totalDegree :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ ≤ ∑ j : Fin k, (p - 1) * (p ^ j.1 * d) := Finset.sum_le_sum fun j _ ↦
          Nat.mul_le_mul ((MvPolynomial.le_degreeOf_of_mem_support j hm).trans (hQ_deg j))
            (hR_deg j)
      _ = ((p - 1) * ∑ j ∈ Finset.range k, p ^ j) * d := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (p ^ k - 1) * d := by rw [geom_sum_mul_prime_sub_one p k]
  · rw [eval_bind₁_eq, show (fun j : Fin k ↦ MvPolynomial.eval (boolToZMod b) (R j)) =
      fun j : Fin k ↦ ((((w b / p ^ j.1) % p : ℕ) : ZMod p)) from funext (hR_eval b), hQ_eval]
    dsimp [ψ]; apply congrArg φ; apply Subtype.ext; dsimp [uVal]
    have hvd (j : Fin k) : (((w b / p ^ j.1) % p : ℕ) : ZMod p).val = (w b / p ^ j.1) % p :=
      ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.out.pos)
    simp_rw [hvd, Fin.sum_univ_eq_sum_range (fun j ↦ ((w b / p ^ j) % p) * p ^ j) k,
      ← mod_prime_pow_eq_sum_digits hp.out.one_lt k (w b), hf_bool b]
    have hwb : ((w b : ℝ) / (p : ℝ) ^ k : ℝ) =
        ((w b / p ^ k : ℕ) : ℝ) + ((w b % p ^ k : ℕ) : ℝ) / (p : ℝ) ^ k := by
      conv_lhs => rw [← Nat.div_add_mod (w b) (p ^ k)]
      push_cast
      rw [add_div, mul_div_cancel_left₀ _ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
    rw [hwb, AddCircle.coe_add, coe_natCast_unitAddCircle, zero_add]

/-! ### Classical Polynomial Degree Lower Bound for OR -/

private lemma prod_one_sub_X_eq_sum {n : ℕ} {R : Type*} [CommRing R] (s : Finset (Fin n)) :
    (∏ i ∈ s, (1 - MvPolynomial.X i : MvPolynomial (Fin n) R)) =
      ∑ t ∈ s.powerset,
        MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) ((-1 : R) ^ t.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))),
      sub_mul, one_mul, Finset.mul_sum, Finset.sum_image (fun u hu v hv huv ↦ by
        have hua : a ∉ u := fun h ↦ ha (Finset.mem_powerset.mp hu h)
        have hva : a ∉ v := fun h ↦ ha (Finset.mem_powerset.mp hv h)
        have h := congrArg (Finset.erase · a) huv
        rwa [Finset.erase_insert hua, Finset.erase_insert hva] at h),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hta : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
    rw [Finset.sum_insert hta, Finset.card_insert_of_notMem hta, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, ← map_neg (MvPolynomial.monomial _), pow_succ']
    simp

/-- Any classical polynomial `P ∈ 𝔽_p[x₁,…,xₙ]` (`p` prime) computing the Boolean `OR` function on
`{0,1}^n` (`P(0) = 0` and `P(x) = 1` for all `x ∈ {0,1}^n \ {0}`) has total degree at least `n`. -/
theorem totalDegree_ge_of_computes_OR {p n : ℕ} [Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)}
    (h0 : MvPolynomial.eval 0 P = 0)
    (h1 : ∀ b : Fin n → Bool, b ≠ (fun _ ↦ false) → MvPolynomial.eval (boolToZMod b) P = 1) :
    n ≤ P.totalDegree := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  let Q : MvPolynomial (Fin n) (ZMod p) :=
    ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i
  have hQ_deg : Q.totalDegree ≤ P.totalDegree :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun m hm ↦
      ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,
        zero_add])).trans <|
        (MvPolynomial.totalDegree_finsetProd _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_X i).le).trans <|
            (Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)).trans
              (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
  have hQ_degOf (i : Fin n) : Q.degreeOf i ≤ 1 :=
    (MvPolynomial.degreeOf_sum_le _ _ _).trans <| Finset.sup_le fun m _ ↦
      (MvPolynomial.degreeOf_C_mul_le _ _ _).trans <|
        (MvPolynomial.degreeOf_prod_le _ _ _).trans <| by
        calc ∑ j ∈ m.support, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)).degreeOf i
            ≤ ∑ j ∈ m.support, (if j = i then 1 else 0) := Finset.sum_le_sum fun j _ ↦ by
              by_cases hji : j = i
              · subst hji; simp
              · simp [hji, MvPolynomial.degreeOf_X_of_ne (Ne.symm hji)]
          _ ≤ 1 := by simp only [Finset.sum_ite_eq']; split_ifs <;> omega
  have hQ_eval (b : Fin n → Bool) :
      MvPolynomial.eval (boolToZMod (m := p) b) Q =
        MvPolynomial.eval (boolToZMod (m := p) b) P := by
    conv_rhs => rw [P.as_sum]
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
      MvPolynomial.eval_monomial, Finsupp.prod]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (P.coeff m * ·) ?_
    by_cases hb : ∀ i ∈ m.support, b i = true
    · rw [Finset.prod_eq_one fun i hi ↦ by simp [boolToZMod_apply, hb i hi],
        Finset.prod_eq_one fun i hi ↦ by simp [boolToZMod_apply, hb i hi]]
    · push Not at hb; obtain ⟨i, hi, hbi⟩ := hb
      have hbf : b i = false := Bool.eq_false_iff.mpr hbi
      rw [Finset.prod_eq_zero hi (by simp [boolToZMod_apply, hbf]), Finset.prod_eq_zero hi
        (by simp [boolToZMod_apply, hbf, zero_pow (Finsupp.mem_support_iff.mp hi)])]
  let R : MvPolynomial (Fin n) (ZMod p) := 1 - ∏ i : Fin n, (1 - MvPolynomial.X i)
  have hR_degOf (i : Fin n) : R.degreeOf i ≤ 1 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans <| by
      rw [MvPolynomial.degreeOf_one]
      exact max_le (Nat.zero_le _) <| (MvPolynomial.degreeOf_prod_le _ _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ by
          simpa using degreeOf_one_sub_X_sub_C_pow (K := ZMod p) i j 0 1).trans (by simp)
  have hR_eval (b : Fin n → Bool) :
      MvPolynomial.eval (boolToZMod (m := p) b) R = if b = (fun _ ↦ false) then 0 else 1 := by
    simp only [R, map_sub, map_one, map_prod, MvPolynomial.eval_X]
    split_ifs with hb
    · subst hb; rw [Finset.prod_eq_one fun _ _ ↦ by simp [boolToZMod_apply], sub_self]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      have hbt : b i = true := by cases h : b i <;> simp_all
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [boolToZMod_apply, hbt]), sub_zero]
  have hQR : Q = R := sub_eq_zero.mp <|
    eq_zero_of_degreeOf_lt_card_of_eval_eq_zero (S := fun _ ↦ ({0, 1} : Finset (ZMod p)))
      (fun i ↦ by
        rw [Finset.card_pair zero_ne_one, sub_eq_add_neg]
        have hneg : (-R).degreeOf i = R.degreeOf i := by
          simp only [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_neg]
        exact (MvPolynomial.degreeOf_add_le i Q (-R)).trans_lt
          (max_lt (Nat.lt_succ_of_le (hQ_degOf i)) (hneg ▸ Nat.lt_succ_of_le (hR_degOf i))))
      (fun x hx ↦ by
        let b : Fin n → Bool := fun i ↦ decide (x i = 1)
        have hbx : boolToZMod (m := p) b = x := by
          ext i; rcases Finset.mem_insert.mp (hx i) with hxi | hxi
          · simp [b, boolToZMod_apply, hxi, (zero_ne_one : (0 : ZMod p) ≠ 1)]
          · simp [b, boolToZMod_apply, Finset.mem_singleton.mp hxi]
        rw [MvPolynomial.eval_sub, ← hbx, hQ_eval b, hR_eval b]
        by_cases hb : b = fun _ ↦ false
        · rw [hb, boolToZMod_false, h0]; simp
        · simp [hb, h1 b hb])
  let mUniv : Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single i 1
  have hmUniv_ne : mUniv ≠ 0 := fun hz ↦ by
    have hval := congrArg (fun f : Fin n →₀ ℕ ↦ f ⟨0, Nat.pos_of_ne_zero hn0⟩) hz
    simp [mUniv, Finsupp.single_apply] at hval
  have hmUniv_deg : mUniv.sum (fun _ e ↦ e) = n := by
    have hsupp : mUniv.support = Finset.univ := by ext i; simp [mUniv, Finsupp.single_apply]
    rw [Finsupp.sum, hsupp]
    simp [show ∀ i : Fin n, mUniv i = 1 from fun i ↦ by simp [mUniv, Finsupp.single_apply]]
  have hR_coeff : R.coeff mUniv = -(-1 : ZMod p) ^ n := by
    have h0ne : (0 : Fin n →₀ ℕ) ≠ mUniv := hmUniv_ne.symm
    rw [show R = 1 - ∏ i : Fin n, (1 - MvPolynomial.X i) from rfl, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h h0ne), zero_sub,
      prod_one_sub_X_eq_sum Finset.univ, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single Finset.univ]
    · simp [mUniv]
    · intro s _ hs
      have hne : ∑ i ∈ s, Finsupp.single i 1 ≠ mUniv := fun heq ↦ hs <| by
        ext i; simp only [Finset.mem_univ, iff_true]
        have h1 := congrArg (Finsupp.applyAddHom i) heq
        simp only [mUniv, map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
        by_contra hi; simp [hi] at h1
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h
  have hR_mem : mUniv ∈ R.support := by
    rw [MvPolynomial.mem_support_iff, hR_coeff]
    exact neg_ne_zero.mpr (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
  calc n = mUniv.sum (fun _ e ↦ e) := hmUniv_deg.symm
    _ ≤ R.totalDegree := Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hR_mem
    _ = Q.totalDegree := by rw [hQR]
    _ ≤ P.totalDegree := hQ_deg

end

end Papers.lipics_ccc_2015_72
