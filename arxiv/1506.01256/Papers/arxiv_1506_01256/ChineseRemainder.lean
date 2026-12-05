module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael Raymond
   Ekodeck, "PDF Steganography based on Chinese Remainder Theorem", arXiv:1506.01256,
   https://arxiv.org/abs/1506.01256. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Theorem, Idempotent Construction, and Garner's Algorithm

Formalization of **Section 4 (`main.tex:84-139`)** of `arXiv:1506.01256`:

* **Theorem 1 (`main.tex:85-97`)**: Integer Chinese Remainder Theorem for a pairwise relatively
  prime family of positive integers `{n_i}_{i=1}^k` and arbitrary integers `a_1, ..., a_k`,
  including existence in `[0, ∏ i, n_i)` and exact uniqueness modulo `N = ∏ i, n_i`.
* **Classic Lagrange/idempotent construction (`main.tex:100-118`, Eq. `(1)` `eeq:n1`)**: explicit
  integers `e_i = b_i c_i` with `b_i = N / n_i` and `c_i ≡ b_i⁻¹ (mod n_i)` satisfying
  `e_j ≡ 1 (mod n_i)` for `j = i` and `e_j ≡ 0 (mod n_i)` for `j ≠ i`, yielding `x = ∑ a_i e_i`.
* **Garner's algorithm (`main.tex:120-137`, citing Menezes–van Oorschot–Vanstone 1996)**:
  iterative mixed-radix CRT reconstruction built directly on `Cslib.crtCombine` from
  `CslibFrontier.Foundations.Data.Nat.ChineseRemainder`.

## Main definitions

* `Papers.arxiv_1506_01256.crtIdempotent`: the classic orthogonal idempotent `e_i = b_i c_i`.
* `Papers.arxiv_1506_01256.crtConstruct`: the explicit sum `∑ i, a_i * e_i`.
* `Papers.arxiv_1506_01256.garner`: Garner's algorithm for pairwise coprime moduli and residues.

## Main results

* `Papers.arxiv_1506_01256.crtIdempotent_modEq_self`,
  `Papers.arxiv_1506_01256.crtIdempotent_modEq_zero`,
  `Papers.arxiv_1506_01256.crtConstruct_modEq`: correctness of the Eq. `(1)` construction.
* `Papers.arxiv_1506_01256.theorem1_chinese_remainder`: Theorem 1 (`main.tex:85-97`).
* `Papers.arxiv_1506_01256.garner_modEq`, `Papers.arxiv_1506_01256.garner_lt_prod`,
  `Papers.arxiv_1506_01256.garner_eq_of_lt`: full correctness of Garner's algorithm.
-/

public section

namespace Papers.arxiv_1506_01256

/-! ### Classic idempotent construction (`main.tex:100-118`, Eq. `(1)`) and Theorem 1 -/

/-- Cofactor `b_i = (∏ j, n j) / n i = ∏_{j ≠ i} n j` for a finite family of moduli. -/
@[expose] def crtCofactor {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, n j

/-- Modular inverse `c_i = b_i⁻¹ mod n_i` via Bezout/GCD inverse (`Nat.gcdA`). -/
@[expose] def crtInv {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : ℤ :=
  Nat.gcdA (crtCofactor n i) (n i)

/-- Classic idempotent `e_i = b_i * c_i` from `main.tex:102-118`. -/
@[expose] def crtIdempotent {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : ℤ :=
  (crtCofactor n i : ℤ) * crtInv n i

/-- Explicit CRT solution `x = ∑ i, a_i * e_i` (`main.tex:112`). -/
@[expose] def crtConstruct {k : ℕ} (n : Fin k → ℕ) (a : Fin k → ℤ) : ℤ :=
  ∑ i : Fin k, a i * crtIdempotent n i

/-- The cofactor `b_i = ∏_{j ≠ i} n_j` satisfies `b_i * n_i = ∏ j, n_j`. -/
theorem crtCofactor_mul_eq_prod {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    crtCofactor n i * n i = ∏ j : Fin k, n j := by
  rw [crtCofactor, mul_comm]
  exact Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i)

/-- If `{n_i}` is pairwise coprime, then `b_i = ∏_{j ≠ i} n_j` is coprime to `n_i`. -/
theorem coprime_crtCofactor {k : ℕ} {n : Fin k → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j)) (i : Fin k) :
    Nat.Coprime (crtCofactor n i) (n i) := by
  rw [crtCofactor, Nat.coprime_comm]
  exact Nat.Coprime.prod_right fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm

/-- Eq. `(1)` (`main.tex:106`, `eeq:n1`): `e_i ≡ 1 (mod n_i)`. -/
theorem crtIdempotent_modEq_self {k : ℕ} {n : Fin k → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j)) (i : Fin k) :
    crtIdempotent n i ≡ 1 [ZMOD (n i : ℤ)] := by
  rw [crtIdempotent, crtInv]
  have hbez := Nat.gcd_eq_gcd_ab (crtCofactor n i) (n i)
  have hgcd : Nat.gcd (crtCofactor n i) (n i) = 1 := coprime_crtCofactor hcop i
  rw [hgcd, Nat.cast_one] at hbez
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdB (crtCofactor n i) (n i), ?_⟩
  linarith

/-- Eq. `(1)` (`main.tex:107`, `eeq:n1`): `e_j ≡ 0 (mod n_i)` for `j ≠ i`. -/
theorem crtIdempotent_modEq_zero {k : ℕ} (n : Fin k → ℕ) {i j : Fin k} (hij : j ≠ i) :
    crtIdempotent n j ≡ 0 [ZMOD (n i : ℤ)] := by
  rw [crtIdempotent, Int.modEq_zero_iff_dvd]
  have hdvd : n i ∣ crtCofactor n j :=
    Finset.dvd_prod_of_mem n (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i⟩)
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdvd) _

private theorem int_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The explicit sum `x = ∑ i, a_i e_i` satisfies `x ≡ a_j (mod n_j)` for all `j`
(`main.tex:116`). -/
theorem crtConstruct_modEq {k : ℕ} {n : Fin k → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j)) (a : Fin k → ℤ) (j : Fin k) :
    crtConstruct n a ≡ a j [ZMOD (n j : ℤ)] := by
  rw [crtConstruct]
  have hsum :
      ∑ i : Fin k, a i * crtIdempotent n i ≡
        ∑ i : Fin k, (if i = j then a j else 0) [ZMOD (n j : ℤ)] := by
    refine int_modEq_sum fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa using (crtIdempotent_modEq_self hcop i).mul_left (a i)
    · simpa [hij] using (crtIdempotent_modEq_zero n hij).mul_left (a i)
  simpa using hsum

private theorem prod_dvd_of_pairwise_coprime_nat {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ Nat.Coprime (n i) (n j)) {m : ℕ}
    (hdvd : ∀ i ∈ s, n i ∣ m) :
    (∏ i ∈ s, n i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (n a) (∏ i ∈ s, n i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hcop_s : Set.Pairwise (s : Set ι) fun i j ↦ Nat.Coprime (n i) (n j) :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hcop_s fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))

private theorem dvd_prod_of_pairwise_coprime_int {k : ℕ} {n : Fin k → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j)) {z : ℤ}
    (hdvd : ∀ i : Fin k, (n i : ℤ) ∣ z) :
    ((∏ i : Fin k, n i : ℕ) : ℤ) ∣ z := by
  have hnat : ∀ i ∈ (Finset.univ : Finset (Fin k)), n i ∣ z.natAbs := fun i _ ↦
    Int.natCast_dvd.mp (hdvd i)
  have hprod : (∏ i : Fin k, n i) ∣ z.natAbs :=
    prod_dvd_of_pairwise_coprime_nat Finset.univ n (fun i _ j _ hij ↦ hcop hij) hnat
  exact Int.natCast_dvd.mpr hprod

/-- **Theorem 1** (`main.tex:85-97`, Chinese Remainder Theorem): for a pairwise relatively prime
family of positive integers `{n_i}_{i=1}^k` and arbitrary integers `a_1, ..., a_k`, there exists
`x : ℤ` with `0 ≤ x < ∏ i, n_i` solving `x ≡ a_i (mod n_i)` for every `i`, and any `a' : ℤ`
solves the system iff `x ≡ a' (mod ∏ i, n_i)`. -/
theorem theorem1_chinese_remainder {k : ℕ} (n : Fin k → ℕ)
    (hpos : ∀ i, 0 < n i)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (a : Fin k → ℤ) :
    ∃ x : ℤ,
      0 ≤ x ∧ x < ((∏ i : Fin k, n i : ℕ) : ℤ) ∧
      (∀ i, x ≡ a i [ZMOD (n i : ℤ)]) ∧
      ∀ a' : ℤ, (∀ i, a' ≡ a i [ZMOD (n i : ℤ)]) ↔ x ≡ a' [ZMOD ((∏ i, n i : ℕ) : ℤ)] := by
  let N : ℕ := ∏ i : Fin k, n i
  have hN_pos : 0 < N :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.ne_of_gt (hpos i))
  have hN_posZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN_pos
  let x : ℤ := crtConstruct n a % (N : ℤ)
  have hx_modN : x ≡ crtConstruct n a [ZMOD (N : ℤ)] := Int.mod_modEq (crtConstruct n a) (N : ℤ)
  have hx_sol : ∀ i : Fin k, x ≡ a i [ZMOD (n i : ℤ)] := fun i ↦ by
    have hdvd : (n i : ℤ) ∣ (N : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem n (Finset.mem_univ i))
    exact (hx_modN.of_dvd hdvd).trans (crtConstruct_modEq hcop a i)
  refine ⟨x, Int.emod_nonneg _ (ne_of_gt hN_posZ), Int.emod_lt_of_pos _ hN_posZ, hx_sol,
    fun a' ↦ ⟨fun ha' ↦ ?_, fun hmod i ↦ ?_⟩⟩
  · rw [Int.modEq_iff_dvd]
    exact dvd_prod_of_pairwise_coprime_int hcop fun i ↦
      Int.modEq_iff_dvd.mp ((hx_sol i).trans (ha' i).symm)
  · have hdvd : (n i : ℤ) ∣ (N : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem n (Finset.mem_univ i))
    exact ((hmod.of_dvd hdvd).symm).trans (hx_sol i)

/-! ### Garner's algorithm (`main.tex:120-137`) built on `Cslib.crtCombine` -/

/-- Compute the Garner modular inverse `C = (∏_{j} m_j)⁻¹ mod L` via the product of individual
inverses modulo `L` (Step 1 of Garner's algorithm, `main.tex:127-131`). -/
@[expose] def garnerCoeff (prev : List ℕ) (L : ℕ) : ℕ :=
  prev.foldl (fun acc m ↦ (Nat.gcdA m L % (L : ℤ)).toNat * acc % L) 1

private theorem natCast_gcdA_mul_eq_one {m L : ℕ} (hL : 0 < L) (hcop : Nat.Coprime m L) :
    (((Nat.gcdA m L % (L : ℤ)).toNat : ℕ) : ZMod L) * (m : ZMod L) = 1 := by
  have hL0 : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hnonneg : 0 ≤ Nat.gcdA m L % (L : ℤ) := Int.emod_nonneg _ hL0
  have hcast : (((Nat.gcdA m L % (L : ℤ)).toNat : ℕ) : ℤ) = Nat.gcdA m L % (L : ℤ) :=
    Int.toNat_of_nonneg hnonneg
  have hbez := Nat.gcd_eq_gcd_ab m L
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hmod : ((Nat.gcdA m L % (L : ℤ)).toNat : ℤ) * (m : ℤ) ≡ 1 [ZMOD (L : ℤ)] := by
    rw [hcast]
    have h1 : (Nat.gcdA m L % (L : ℤ)) * (m : ℤ) ≡ Nat.gcdA m L * (m : ℤ) [ZMOD (L : ℤ)] :=
      (Int.mod_modEq (Nat.gcdA m L) (L : ℤ)).mul_right (m : ℤ)
    refine h1.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB m L, ?_⟩
    linarith
  have hz' := (ZMod.intCast_eq_intCast_iff _ _ L).mpr hmod
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_one] using hz'

private theorem garnerCoeff_spec (prev : List ℕ) {L : ℕ} (hL : 0 < L)
    (hcop : ∀ m ∈ prev, Nat.Coprime m L) :
    (garnerCoeff prev L : ZMod L) * (prev.prod : ZMod L) = 1 := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (∀ m ∈ l, Nat.Coprime m L) →
      ((l.foldl (fun a m ↦ (Nat.gcdA m L % (L : ℤ)).toNat * a % L) acc : ℕ) : ZMod L) *
        (l.prod : ZMod L) = (acc : ZMod L) := by
    intro l
    induction l with
    | nil =>
      intro acc _; simp
    | cons m tl ih =>
      intro acc hcl
      have hm : Nat.Coprime m L := hcl m List.mem_cons_self
      have htl : ∀ x ∈ tl, Nat.Coprime x L := fun x hx ↦ hcl x (List.mem_cons_of_mem m hx)
      simp only [List.foldl_cons, List.prod_cons, Nat.cast_mul]
      have hrec := ih ((Nat.gcdA m L % (L : ℤ)).toNat * acc % L) htl
      have hstep :
          (((Nat.gcdA m L % (L : ℤ)).toNat * acc % L : ℕ) : ZMod L) =
            (((Nat.gcdA m L % (L : ℤ)).toNat : ℕ) : ZMod L) * (acc : ZMod L) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      calc
        ((tl.foldl (fun a m ↦ (Nat.gcdA m L % (L : ℤ)).toNat * a % L)
            ((Nat.gcdA m L % (L : ℤ)).toNat * acc % L) : ℕ) : ZMod L) *
            ((m : ZMod L) * (tl.prod : ZMod L))
            = (((tl.foldl (fun a m ↦ (Nat.gcdA m L % (L : ℤ)).toNat * a % L)
                ((Nat.gcdA m L % (L : ℤ)).toNat * acc % L) : ℕ) : ZMod L) * (tl.prod : ZMod L)) *
              (m : ZMod L) := by ring
        _ = ((((Nat.gcdA m L % (L : ℤ)).toNat * acc % L : ℕ) : ZMod L)) * (m : ZMod L) := by
              rw [hrec]
        _ = ((((Nat.gcdA m L % (L : ℤ)).toNat : ℕ) : ZMod L) * (m : ZMod L)) *
              (acc : ZMod L) := by rw [hstep]; ring
        _ = (acc : ZMod L) := by rw [natCast_gcdA_mul_eq_one hL hm, one_mul]
  simpa [garnerCoeff] using hfold prev 1 hcop

/-- Auxiliary step-by-step worker for Garner's algorithm (`main.tex:126-136`), accumulating
previously processed moduli `prev` and the mixed-radix value `x` via `Cslib.crtCombine`. -/
@[expose] def garnerLoop (prev : List ℕ) (x : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => x
  | _, [] => x
  | m :: ms, v :: vs =>
    let C := garnerCoeff prev m
    let x' := Cslib.crtCombine prev.prod m x v C
    garnerLoop (prev ++ [m]) x' ms vs

/-- **Garner's algorithm for CRT** (`main.tex:122-137`, citing Menezes–van Oorschot–Vanstone 1996):
given pairwise coprime positive moduli `ms` and corresponding residues `vs`, returns the unique
`x < ms.prod` satisfying `x ≡ vs[i] [MOD ms[i]]` for all `i`. -/
@[expose] def garner : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | m :: ms, v :: vs => garnerLoop [m] (v % m) ms vs

private theorem garnerLoop_spec :
    ∀ (ms vs prev : List ℕ) (x : ℕ) (hlen : ms.length = vs.length),
      (∀ m ∈ prev, 0 < m) →
      (∀ m ∈ ms, 0 < m) →
      prev.Pairwise Nat.Coprime →
      ms.Pairwise Nat.Coprime →
      (∀ a ∈ prev, ∀ b ∈ ms, Nat.Coprime a b) →
      x < prev.prod →
      (garnerLoop prev x ms vs < (prev ++ ms).prod) ∧
      (garnerLoop prev x ms vs ≡ x [MOD prev.prod]) ∧
      (∀ (i : ℕ) (hi : i < ms.length),
        garnerLoop prev x ms vs ≡ vs[i]'(hlen ▸ hi) [MOD ms[i]]) := by
  intro ms
  induction ms with
  | nil =>
    intro vs prev x _ _ _ _ _ _ hx
    simp only [garnerLoop, List.append_nil]
    exact ⟨hx, Nat.ModEq.refl x, fun i hi ↦ by simp at hi⟩
  | cons m ms ih =>
    intro vs prev x hlen hprev_pos hms_pos hprev_cop hms_cop hcross hx
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      have hlen' : ms.length = vs.length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen
      have hm_pos : 0 < m := hms_pos m List.mem_cons_self
      have hms_pos' : ∀ q ∈ ms, 0 < q := fun q hq ↦ hms_pos q (List.mem_cons_of_mem m hq)
      rw [List.pairwise_cons] at hms_cop
      have hprev_m_cop : ∀ a ∈ prev, Nat.Coprime a m :=
        fun a ha ↦ hcross a ha m List.mem_cons_self
      have hprev'_pos : ∀ q ∈ prev ++ [m], 0 < q := by
        intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hprev_pos q h1
        · simp only [List.mem_singleton] at h2; exact h2 ▸ hm_pos
      have hprev'_cop : (prev ++ [m]).Pairwise Nat.Coprime := by
        rw [List.pairwise_append]
        refine ⟨hprev_cop, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
        simp only [List.mem_singleton] at hb
        exact hb ▸ hprev_m_cop a ha
      have hcross' : ∀ a ∈ prev ++ [m], ∀ b ∈ ms, Nat.Coprime a b := by
        intro a ha b hb
        rcases List.mem_append.mp ha with h1 | h2
        · exact hcross a h1 b (List.mem_cons_of_mem m hb)
        · simp only [List.mem_singleton] at h2
          exact h2 ▸ hms_cop.1 b hb
      let C := garnerCoeff prev m
      let x' := Cslib.crtCombine prev.prod m x v C
      have hinv : (C : ZMod m) * (prev.prod : ZMod m) = 1 :=
        garnerCoeff_spec prev hm_pos hprev_m_cop
      have hx'lt : x' < (prev ++ [m]).prod := by
        rw [List.prod_append, List.prod_singleton]
        exact Cslib.crtCombine_lt hx hm_pos v C
      have hrec := ih vs (prev ++ [m]) x' hlen' hprev'_pos hms_pos' hprev'_cop hms_cop.2
        hcross' hx'lt
      have hprod_eq : ((prev ++ [m]) ++ ms).prod = (prev ++ (m :: ms)).prod := by
        simp [List.append_assoc]
      have hmod_prev_m : garnerLoop (prev ++ [m]) x' ms vs ≡ x' [MOD prev.prod * m] := by
        simpa [List.prod_append, List.prod_singleton] using hrec.2.1
      refine ⟨?_, ?_, ?_⟩
      · simpa [garnerLoop, hprod_eq] using hrec.1
      · exact (hmod_prev_m.of_dvd (dvd_mul_right prev.prod m)).trans
          (Cslib.crtCombine_modEq_left prev.prod m x v C)
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact (hmod_prev_m.of_dvd (dvd_mul_left m prev.prod)).trans
            (Cslib.crtCombine_modEq_right hm_pos hinv x v)
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hrec.2.2 j (by simpa using hi)

/-- Garner's algorithm returns a value strictly less than `ms.prod` when `ms` is nonempty,
positive, and pairwise coprime (with `ms.length = vs.length`). -/
theorem garner_lt_prod {ms vs : List ℕ} (hne : ms ≠ []) (hlen : ms.length = vs.length)
    (hpos : ∀ m ∈ ms, 0 < m) (hcop : ms.Pairwise Nat.Coprime) :
    garner ms vs < ms.prod := by
  cases ms with
  | nil => exact absurd rfl hne
  | cons m ms =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      have hlen' : ms.length = vs.length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen
      rw [List.pairwise_cons] at hcop
      have hm_pos : 0 < m := hpos m List.mem_cons_self
      have hspec := garnerLoop_spec ms vs [m] (v % m) hlen'
        (fun q hq ↦ by simp only [List.mem_singleton] at hq; exact hq ▸ hm_pos)
        (fun q hq ↦ hpos q (List.mem_cons_of_mem m hq))
        (List.pairwise_singleton _ _) hcop.2
        (fun a ha b hb ↦ by simp only [List.mem_singleton] at ha; exact ha ▸ hcop.1 b hb)
        (by simpa using Nat.mod_lt v hm_pos)
      simpa [garner] using hspec.1

/-- Garner's algorithm satisfies every congruence `garner ms vs ≡ vs[i] [MOD ms[i]]`. -/
theorem garner_modEq {ms vs : List ℕ} (hlen : ms.length = vs.length)
    (hpos : ∀ m ∈ ms, 0 < m) (hcop : ms.Pairwise Nat.Coprime)
    (i : ℕ) (hi : i < ms.length) :
    garner ms vs ≡ vs[i]'(hlen ▸ hi) [MOD ms[i]] := by
  cases ms with
  | nil => simp at hi
  | cons m ms =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      have hlen' : ms.length = vs.length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen
      rw [List.pairwise_cons] at hcop
      have hm_pos : 0 < m := hpos m List.mem_cons_self
      have hspec := garnerLoop_spec ms vs [m] (v % m) hlen'
        (fun q hq ↦ by simp only [List.mem_singleton] at hq; exact hq ▸ hm_pos)
        (fun q hq ↦ hpos q (List.mem_cons_of_mem m hq))
        (List.pairwise_singleton _ _) hcop.2
        (fun a ha b hb ↦ by simp only [List.mem_singleton] at ha; exact ha ▸ hcop.1 b hb)
        (by simpa using Nat.mod_lt v hm_pos)
      cases i with
      | zero =>
        simp only [garner, List.getElem_cons_zero]
        exact (by simpa using hspec.2.1 : garnerLoop [m] (v % m) ms vs ≡ v % m [MOD m]).trans
          (Nat.mod_modEq v m)
      | succ j =>
        simpa [garner] using hspec.2.2 j (by simpa using hi)

/-- Exact CRT reconstruction via Garner's algorithm: for any `x < ms.prod`, applying `garner` to
the residues `ms.map (x % ·)` recovers `x` identically. -/
theorem garner_eq_of_lt {ms : List ℕ} (hne : ms ≠ []) (hpos : ∀ m ∈ ms, 0 < m)
    (hcop : ms.Pairwise Nat.Coprime) {x : ℕ} (hx : x < ms.prod) :
    garner ms (ms.map (x % ·)) = x := by
  have hlen : ms.length = (ms.map (x % ·)).length := by simp
  have hlt : garner ms (ms.map (x % ·)) < ms.prod := garner_lt_prod hne hlen hpos hcop
  have hmod_all : ∀ i : Fin ms.length, garner ms (ms.map (x % ·)) ≡ x [MOD ms[i.val]] := by
    intro i
    have h1 := garner_modEq hlen hpos hcop i.val i.isLt
    simp only [List.getElem_map] at h1
    exact h1.trans (Nat.mod_modEq x ms[i.val])
  have hmod_prod : garner ms (ms.map (x % ·)) ≡ x [MOD ms.prod] :=
    (Nat.modEq_list_prod_iff hcop).mpr hmod_all
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hx] at hmod_prod

/-- Two-modulus specialization of Garner's algorithm (`p₁, p₂` coprime positive integers), used
by Approaches 1, 3, and 4 (`main.tex:273, 643, 741`). -/
theorem garner_two_eq {p₁ p₂ x : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hcop : Nat.Coprime p₁ p₂)
    (hx : x < p₁ * p₂) :
    garner [p₁, p₂] [x % p₁, x % p₂] = x := by
  have h := garner_eq_of_lt (ms := [p₁, p₂]) (List.cons_ne_nil _ _)
    (by intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
    (List.pairwise_cons.mpr ⟨fun b hb ↦ by
      simp only [List.mem_singleton] at hb; exact hb ▸ hcop, List.pairwise_singleton _ _⟩)
    (by simpa using hx)
  simpa using h

/-- Joint non-vacuity witness for Theorem 1 and Garner's algorithm on three coprime moduli
`3, 5, 7` and target `x = 53 < 105`. -/
theorem theorem1_and_garner_witness :
    garner [3, 5, 7] [53 % 3, 53 % 5, 53 % 7] = 53 ∧
    crtConstruct ![3, 5, 7] ![2, 3, 4] ≡ 53 [ZMOD 105] := by
  refine ⟨?_, ?_⟩
  · exact garner_eq_of_lt (ms := [3, 5, 7]) (by decide) (by decide) (by decide) (by decide)
  · have hcop : Pairwise fun i j : Fin 3 ↦ Nat.Coprime ((![3, 5, 7] : Fin 3 → ℕ) i)
        ((![3, 5, 7] : Fin 3 → ℕ) j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    have h1 := crtConstruct_modEq hcop ![2, 3, 4]
    have h53 : ∀ i : Fin 3,
        (53 : ℤ) ≡ (![2, 3, 4] : Fin 3 → ℤ) i [ZMOD ((![3, 5, 7] : Fin 3 → ℕ) i : ℤ)] := by
      intro i; fin_cases i <;> decide
    have hdvd : ((∏ i : Fin 3, (![3, 5, 7] : Fin 3 → ℕ) i : ℕ) : ℤ) ∣
        (53 - crtConstruct ![3, 5, 7] ![2, 3, 4]) :=
      dvd_prod_of_pairwise_coprime_int hcop fun i ↦
        Int.modEq_iff_dvd.mp ((h1 i).trans (h53 i).symm)
    have hprod : ((∏ i : Fin 3, (![3, 5, 7] : Fin 3 → ℕ) i : ℕ) : ℤ) = 105 := by decide
    rw [hprod] at hdvd
    exact Int.modEq_iff_dvd.mpr hdvd

end Papers.arxiv_1506_01256
