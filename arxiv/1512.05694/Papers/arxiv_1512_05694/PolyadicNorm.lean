module

public import Mathlib.Data.PNat.Prime
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.Completion
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Ring

import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

/-!
# Generalized Polyadic Norms and Completions of the Integers

Formalization of the definitions of arithmetic norms, sets closed to divisibility (CD-sets),
cofinal sequences, generalized polyadic norms `‖a‖_A = ∑_{n=1}^∞ (1 - χ_{(B_n)}(a)) / 2^n`,
their compact ring completions, and the identifications of the two canonical special cases:
the polyadic integers (isomorphic and homeomorphic to `Additive TauCeti.zHat.{0}`) and the
`p`-adic integers (isomorphic and homeomorphic to `ℤ_[p]`).

## Main declarations

* `Papers.arxiv_1512_05694.IsArithNorm`, `Papers.arxiv_1512_05694.IsCDSet`,
  `Papers.arxiv_1512_05694.IsCofinalSeq`: arithmetic norms on `ℤ`, sets of positive integers closed
  under divisibility and finite least common multiples, and cofinal sequences in such sets.
* `Papers.arxiv_1512_05694.generalizedPolyadicNorm`,
  `Papers.arxiv_1512_05694.summable_generalizedPolyadicNorm`,
  `Papers.arxiv_1512_05694.isArithNorm_generalizedPolyadicNorm`: the generalized polyadic norm
  induced by a cofinal sequence, summability of its defining series, and verification of the
  arithmetic norm axioms.
* `Papers.arxiv_1512_05694.PolyadicPreInt`, `Papers.arxiv_1512_05694.GeneralizedPolyadicInt`:
  the integers endowed with the metric ring structure from `generalizedPolyadicNorm`, and their
  uniform completion as a compact metric commutative topological ring containing `ℕ+` and `ℤ`
  densely.
* `Papers.arxiv_1512_05694.isCDSet_univ`, `Papers.arxiv_1512_05694.infinite_univ_pnat`,
  `Papers.arxiv_1512_05694.factorialSeq`, `Papers.arxiv_1512_05694.isCofinalSeq_factorial`,
  `Papers.arxiv_1512_05694.PolyadicIntegers`,
  `Papers.arxiv_1512_05694.polyadicIntegersRingEquivZHat`,
  `Papers.arxiv_1512_05694.isHomeomorph_polyadicIntegersRingEquivZHat`: identification of the
  polyadic integers associated with `Set.univ` and `Nat.factorial (n + 1)` with
  `Additive TauCeti.zHat.{0}`.
* `Papers.arxiv_1512_05694.padicCDSet`, `Papers.arxiv_1512_05694.isCDSet_padicCDSet`,
  `Papers.arxiv_1512_05694.infinite_padicCDSet`, `Papers.arxiv_1512_05694.primePowSeq`,
  `Papers.arxiv_1512_05694.isCofinalSeq_primePow`,
  `Papers.arxiv_1512_05694.padicCompletionRingEquivPadicInt`,
  `Papers.arxiv_1512_05694.isHomeomorph_padicCompletionRingEquivPadicInt`: identification of the
  `p`-adic completion associated with `{p^k}` and `p^n` with `ℤ_[p]`.

## Source correspondence

`arXiv:1512.05694v1` (`main.tex`, lines 103–125):

* Lines 103–107 (definition of arithmetic norm, extended to `ℤ`):
  `Papers.arxiv_1512_05694.IsArithNorm`.
* Lines 112–115 (CD-sets): `Papers.arxiv_1512_05694.IsCDSet`.
* Lines 117–123 (cofinal sequence, generalized polyadic norm, and completion):
  `Papers.arxiv_1512_05694.IsCofinalSeq`, `Papers.arxiv_1512_05694.generalizedPolyadicNorm`,
  `Papers.arxiv_1512_05694.summable_generalizedPolyadicNorm`,
  `Papers.arxiv_1512_05694.isArithNorm_generalizedPolyadicNorm`,
  `Papers.arxiv_1512_05694.PolyadicPreInt`, `Papers.arxiv_1512_05694.GeneralizedPolyadicInt`,
  `Papers.arxiv_1512_05694.compactSpace_generalizedPolyadicInt`,
  `Papers.arxiv_1512_05694.denseRange_pnatCast_generalizedPolyadicInt`.
* Line 124 (polyadic integers): `Papers.arxiv_1512_05694.isCDSet_univ`,
  `Papers.arxiv_1512_05694.infinite_univ_pnat`, `Papers.arxiv_1512_05694.factorialSeq`,
  `Papers.arxiv_1512_05694.isCofinalSeq_factorial`, `Papers.arxiv_1512_05694.PolyadicIntegers`,
  `Papers.arxiv_1512_05694.polyadicIntegersRingEquivZHat`,
  `Papers.arxiv_1512_05694.isHomeomorph_polyadicIntegersRingEquivZHat`.
* Lines 124–125 (`p`-adic integers): `Papers.arxiv_1512_05694.padicCDSet`,
  `Papers.arxiv_1512_05694.isCDSet_padicCDSet`, `Papers.arxiv_1512_05694.infinite_padicCDSet`,
  `Papers.arxiv_1512_05694.primePowSeq`, `Papers.arxiv_1512_05694.isCofinalSeq_primePow`,
  `Papers.arxiv_1512_05694.padicCompletionRingEquivPadicInt`,
  `Papers.arxiv_1512_05694.isHomeomorph_padicCompletionRingEquivPadicInt`.
-/

public section

namespace Papers.arxiv_1512_05694

/-! ### Arithmetic norms on `ℤ` -/

/-- An arithmetic norm on `ℤ` is a nonnegative, symmetric, subadditive function `f : ℤ → ℝ`
vanishing only at `0` and satisfying `f (a * b) ≤ f b`. -/
@[expose] def IsArithNorm (f : ℤ → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧ (∀ a, f a = 0 ↔ a = 0) ∧ (∀ a, f (-a) = f a) ∧
    (∀ a b, f (a + b) ≤ f a + f b) ∧ (∀ a b, f (a * b) ≤ f b)

/-- Unfolding lemma for `IsArithNorm`. -/
theorem isArithNorm_def {f : ℤ → ℝ} :
    IsArithNorm f ↔
      (∀ a, 0 ≤ f a) ∧ (∀ a, f a = 0 ↔ a = 0) ∧ (∀ a, f (-a) = f a) ∧
        (∀ a b, f (a + b) ≤ f a + f b) ∧ (∀ a b, f (a * b) ≤ f b) :=
  Iff.rfl

/-- An arithmetic norm takes nonnegative values. -/
theorem IsArithNorm.nonneg {f : ℤ → ℝ} (hf : IsArithNorm f) (a : ℤ) : 0 ≤ f a :=
  hf.1 a

/-- An arithmetic norm vanishes precisely at `0`. -/
theorem IsArithNorm.eq_zero_iff {f : ℤ → ℝ} (hf : IsArithNorm f) (a : ℤ) : f a = 0 ↔ a = 0 :=
  hf.2.1 a

/-- An arithmetic norm is strictly positive on positive integers. -/
theorem IsArithNorm.pos_of_pnat {f : ℤ → ℝ} (hf : IsArithNorm f) (n : ℕ+) : 0 < f (n : ℤ) :=
  (hf.nonneg (n : ℤ)).lt_of_ne'
    (mt (hf.eq_zero_iff (n : ℤ)).mp (Int.natCast_ne_zero.mpr n.ne_zero))

/-- An arithmetic norm is invariant under negation. -/
theorem IsArithNorm.neg {f : ℤ → ℝ} (hf : IsArithNorm f) (a : ℤ) : f (-a) = f a :=
  hf.2.2.1 a

/-- An arithmetic norm satisfies the triangle inequality. -/
theorem IsArithNorm.add_le {f : ℤ → ℝ} (hf : IsArithNorm f) (a b : ℤ) : f (a + b) ≤ f a + f b :=
  hf.2.2.2.1 a b

/-- An arithmetic norm does not increase under left multiplication. -/
theorem IsArithNorm.mul_le {f : ℤ → ℝ} (hf : IsArithNorm f) (a b : ℤ) : f (a * b) ≤ f b :=
  hf.2.2.2.2 a b

/-- An arithmetic norm does not increase under right multiplication. -/
theorem IsArithNorm.mul_le_left {f : ℤ → ℝ} (hf : IsArithNorm f) (a b : ℤ) : f (a * b) ≤ f a := by
  rw [mul_comm]
  exact hf.mul_le b a

/-! ### Sets closed to divisibility and cofinal sequences -/

/-- A subset `A ⊆ ℕ+` is *closed to divisibility* (a CD-set) if `1 ∈ A`, `A` is closed under
taking divisors, and `A` is closed under binary least common multiples. -/
@[expose] def IsCDSet (A : Set ℕ+) : Prop :=
  (1 : ℕ+) ∈ A ∧ (∀ ⦃m d : ℕ+⦄, m ∈ A → d ∣ m → d ∈ A) ∧
    (∀ ⦃m₁ m₂ : ℕ+⦄, m₁ ∈ A → m₂ ∈ A → PNat.lcm m₁ m₂ ∈ A)

/-- Unfolding lemma for `IsCDSet`. -/
theorem isCDSet_def {A : Set ℕ+} :
    IsCDSet A ↔
      (1 : ℕ+) ∈ A ∧ (∀ ⦃m d : ℕ+⦄, m ∈ A → d ∣ m → d ∈ A) ∧
        (∀ ⦃m₁ m₂ : ℕ+⦄, m₁ ∈ A → m₂ ∈ A → PNat.lcm m₁ m₂ ∈ A) :=
  Iff.rfl

/-- Every CD-set contains `1`. -/
theorem IsCDSet.one_mem {A : Set ℕ+} (hA : IsCDSet A) : (1 : ℕ+) ∈ A :=
  hA.1

/-- Every divisor of an element of a CD-set lies in the CD-set. -/
theorem IsCDSet.mem_of_dvd {A : Set ℕ+} (hA : IsCDSet A) {m d : ℕ+} (hm : m ∈ A) (hd : d ∣ m) :
    d ∈ A :=
  hA.2.1 hm hd

/-- A CD-set is closed under binary least common multiples. -/
theorem IsCDSet.lcm_mem {A : Set ℕ+} (hA : IsCDSet A) {m₁ m₂ : ℕ+} (h₁ : m₁ ∈ A) (h₂ : m₂ ∈ A) :
    PNat.lcm m₁ m₂ ∈ A :=
  hA.2.2 h₁ h₂

/-- A CD-set is closed under least common multiples of finite subsets. -/
theorem IsCDSet.finset_lcm_mem {A : Set ℕ+} (hA : IsCDSet A) (s : Finset ℕ+)
    (hs : ∀ m ∈ s, m ∈ A) :
    (⟨s.lcm (fun m : ℕ+ ↦ (m : ℕ)),
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun m _ ↦ m.ne_zero)⟩ : ℕ+) ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 :
        (⟨(∅ : Finset ℕ+).lcm (fun m : ℕ+ ↦ (m : ℕ)),
          Nat.pos_of_ne_zero
            (Finset.lcm_ne_zero_iff.mpr fun m _ ↦ m.ne_zero)⟩ : ℕ+) = 1 :=
      PNat.eq rfl
    rw [h1]
    exact hA.one_mem
  | insert a s ha ih =>
    have haA : a ∈ A := hs a (Finset.mem_insert_self a s)
    have hsA : ∀ m ∈ s, m ∈ A := fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
    have hSub :
        (⟨s.lcm (fun m : ℕ+ ↦ (m : ℕ)),
          Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun m _ ↦ m.ne_zero)⟩ : ℕ+) ∈ A :=
      ih hsA
    have hEq :
        (⟨(insert a s).lcm (fun m : ℕ+ ↦ (m : ℕ)),
          Nat.pos_of_ne_zero
            (Finset.lcm_ne_zero_iff.mpr fun m _ ↦ m.ne_zero)⟩ : ℕ+) =
        PNat.lcm a ⟨s.lcm (fun m : ℕ+ ↦ (m : ℕ)),
          Nat.pos_of_ne_zero
            (Finset.lcm_ne_zero_iff.mpr fun m _ ↦ m.ne_zero)⟩ := by
      apply PNat.eq
      simp only [Finset.lcm_insert, lcm_eq_nat_lcm]
      rfl
    rw [hEq]
    exact hA.lcm_mem haA hSub

/-- Any infinite subset of `ℕ+` contains an element strictly greater than a given `n : ℕ+`. -/
theorem IsCDSet.exists_gt_of_infinite {A : Set ℕ+} (hAinf : A.Infinite) (n : ℕ+) :
    ∃ m ∈ A, n < m := by
  have hFin : (Set.Iic n).Finite :=
    Set.finite_le_nat (n : ℕ) |>.preimage Subtype.coe_injective.injOn
  obtain ⟨m, hmA, hmNot⟩ := (hAinf.sdiff hFin).nonempty
  exact ⟨m, hmA, not_le.mp hmNot⟩

/-- A sequence `B : ℕ → ℕ+` is *cofinal* in `A ⊆ ℕ+` if every `B n` lies in `A` and every
`d ∈ A` divides `B n` for all sufficiently large `n`. -/
@[expose] def IsCofinalSeq (A : Set ℕ+) (B : ℕ → ℕ+) : Prop :=
  (∀ n, B n ∈ A) ∧ (∀ d ∈ A, ∃ n₀ : ℕ, ∀ n, n₀ < n → d ∣ B n)

/-- Unfolding lemma for `IsCofinalSeq`. -/
theorem isCofinalSeq_def {A : Set ℕ+} {B : ℕ → ℕ+} :
    IsCofinalSeq A B ↔ (∀ n, B n ∈ A) ∧ (∀ d ∈ A, ∃ n₀ : ℕ, ∀ n, n₀ < n → d ∣ B n) :=
  Iff.rfl

/-- Every term of a cofinal sequence in `A` belongs to `A`. -/
theorem IsCofinalSeq.mem {A : Set ℕ+} {B : ℕ → ℕ+} (hB : IsCofinalSeq A B) (n : ℕ) : B n ∈ A :=
  hB.1 n

/-- Every element of `A` divides all sufficiently late terms of a cofinal sequence. -/
theorem IsCofinalSeq.exists_dvd {A : Set ℕ+} {B : ℕ → ℕ+} (hB : IsCofinalSeq A B)
    {d : ℕ+} (hd : d ∈ A) : ∃ n₀ : ℕ, ∀ n, n₀ < n → d ∣ B n :=
  hB.2 d hd

/-- Every element of `A` divides at least one term of a cofinal sequence. -/
theorem IsCofinalSeq.exists_index_dvd {A : Set ℕ+} {B : ℕ → ℕ+} (hB : IsCofinalSeq A B)
    {d : ℕ+} (hd : d ∈ A) : ∃ n : ℕ, d ∣ B n := by
  obtain ⟨n₀, hn₀⟩ := hB.exists_dvd hd
  exact ⟨n₀ + 1, hn₀ (n₀ + 1) (Nat.lt_succ_self n₀)⟩

/-! ### Generalized polyadic norm -/

/-- The generalized polyadic norm on `ℤ` induced by a sequence `B : ℕ → ℕ+`:
`‖a‖ = ∑' n, (if (B n : ℤ) ∣ a then 0 else 1) / 2 ^ (n + 1)`. -/
@[expose] noncomputable def generalizedPolyadicNorm (B : ℕ → ℕ+) (a : ℤ) : ℝ :=
  ∑' n : ℕ, (if (B n : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1)

/-- Unfolding lemma for `generalizedPolyadicNorm`. -/
theorem generalizedPolyadicNorm_def (B : ℕ → ℕ+) (a : ℤ) :
    generalizedPolyadicNorm B a =
      ∑' n : ℕ, (if (B n : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) :=
  rfl

private theorem generalizedPolyadicNorm_term_nonneg (B : ℕ → ℕ+) (a : ℤ) (n : ℕ) :
    0 ≤ (if (B n : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) := by
  refine div_nonneg ?_ (by positivity)
  split_ifs <;> norm_num

private theorem generalizedPolyadicNorm_term_le (B : ℕ → ℕ+) (a : ℤ) (n : ℕ) :
    (if (B n : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) ≤ (1 : ℝ) / 2 / (2 : ℝ) ^ n := by
  have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 1) = (1 : ℝ) / 2 / (2 : ℝ) ^ n := by
    rw [pow_succ, div_div, mul_comm]
  rw [← hpow]
  split_ifs
  · rw [zero_div]
    positivity
  · exact le_rfl

/-- The series defining `generalizedPolyadicNorm B a` is summable for every `B` and `a`. -/
theorem summable_generalizedPolyadicNorm (B : ℕ → ℕ+) (a : ℤ) :
    Summable fun n : ℕ ↦ (if (B n : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) :=
  Summable.of_nonneg_of_le (generalizedPolyadicNorm_term_nonneg B a)
    (generalizedPolyadicNorm_term_le B a) (summable_geometric_two' 1)

/-- The generalized polyadic norm of `0` is `0`. -/
@[simp]
theorem generalizedPolyadicNorm_zero (B : ℕ → ℕ+) : generalizedPolyadicNorm B 0 = 0 := by
  simp [generalizedPolyadicNorm]

/-- The generalized polyadic norm is nonnegative. -/
theorem generalizedPolyadicNorm_nonneg (B : ℕ → ℕ+) (a : ℤ) :
    0 ≤ generalizedPolyadicNorm B a :=
  tsum_nonneg (generalizedPolyadicNorm_term_nonneg B a)

/-- The generalized polyadic norm is bounded above by `1`. -/
theorem generalizedPolyadicNorm_le_one (B : ℕ → ℕ+) (a : ℤ) :
    generalizedPolyadicNorm B a ≤ 1 := by
  have hle := Summable.tsum_le_tsum (generalizedPolyadicNorm_term_le B a)
    (summable_generalizedPolyadicNorm B a) (summable_geometric_two' 1)
  rw [tsum_geometric_two' 1] at hle
  exact hle

/-- Negation preserves the generalized polyadic norm. -/
@[simp]
theorem generalizedPolyadicNorm_neg (B : ℕ → ℕ+) (a : ℤ) :
    generalizedPolyadicNorm B (-a) = generalizedPolyadicNorm B a := by
  simp only [generalizedPolyadicNorm, dvd_neg]

/-- The generalized polyadic norm satisfies the triangle inequality. -/
theorem generalizedPolyadicNorm_add_le (B : ℕ → ℕ+) (a b : ℤ) :
    generalizedPolyadicNorm B (a + b) ≤
      generalizedPolyadicNorm B a + generalizedPolyadicNorm B b := by
  have hpt : ∀ n : ℕ,
      (if (B n : ℤ) ∣ a + b then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) ≤
        (if (B n : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) +
          (if (B n : ℤ) ∣ b then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) := by
    intro n
    by_cases ha : (B n : ℤ) ∣ a <;> by_cases hb : (B n : ℤ) ∣ b
    · have hab : (B n : ℤ) ∣ a + b := dvd_add ha hb
      simp [ha, hb, hab]
    · simp only [ha, ↓reduceIte, hb, zero_div, zero_add]
      split_ifs
      · rw [zero_div]
        positivity
      · exact le_rfl
    · simp only [ha, ↓reduceIte, hb, zero_div, add_zero]
      split_ifs
      · rw [zero_div]
        positivity
      · exact le_rfl
    · simp only [ha, ↓reduceIte, hb]
      split_ifs
      · rw [zero_div]
        positivity
      · have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (n + 1) := by positivity
        linarith
  have hsum := Summable.tsum_le_tsum hpt (summable_generalizedPolyadicNorm B (a + b))
    ((summable_generalizedPolyadicNorm B a).add (summable_generalizedPolyadicNorm B b))
  rwa [Summable.tsum_add (summable_generalizedPolyadicNorm B a)
    (summable_generalizedPolyadicNorm B b)] at hsum

/-- Left multiplication does not increase the generalized polyadic norm. -/
theorem generalizedPolyadicNorm_mul_le (B : ℕ → ℕ+) (a b : ℤ) :
    generalizedPolyadicNorm B (a * b) ≤ generalizedPolyadicNorm B b := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_generalizedPolyadicNorm B (a * b)) (summable_generalizedPolyadicNorm B b)
  by_cases hb : (B n : ℤ) ∣ b
  · have hab : (B n : ℤ) ∣ a * b := dvd_mul_of_dvd_right hb a
    simp [hb, hab]
  · simp only [hb, ↓reduceIte]
    split_ifs
    · rw [zero_div]
      positivity
    · exact le_rfl

/-- If every `B k` for `k < N` divides `a`, then `generalizedPolyadicNorm B a ≤ (1 / 2 : ℝ) ^ N`. -/
theorem generalizedPolyadicNorm_le_pow_of_forall_dvd (B : ℕ → ℕ+) {a : ℤ} {N : ℕ}
    (h : ∀ k < N, (B k : ℤ) ∣ a) :
    generalizedPolyadicNorm B a ≤ (1 / 2 : ℝ) ^ N := by
  have hsplit := Summable.sum_add_tsum_nat_add N (summable_generalizedPolyadicNorm B a)
  have hhead :
      (∑ k ∈ Finset.range N,
        (if (B k : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      split_ifs with hd
      · exact zero_div _
      · exact absurd (h k (Finset.mem_range.mp hk)) hd
  have htail_summable :
      Summable fun n : ℕ ↦
        (if (B (n + N) : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + N + 1) :=
    (summable_nat_add_iff N).mpr (summable_generalizedPolyadicNorm B a)
  have hbound_summable : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 / (2 : ℝ) ^ n) :=
    (summable_geometric_two' 1).mul_left ((1 / 2 : ℝ) ^ N)
  have hpt : ∀ n : ℕ,
      (if (B (n + N) : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + N + 1) ≤
        (1 / 2 : ℝ) ^ N * (1 / 2 / (2 : ℝ) ^ n) := by
    intro n
    have heq : (1 / 2 : ℝ) ^ N * (1 / 2 / (2 : ℝ) ^ n) = (1 : ℝ) / (2 : ℝ) ^ (n + N + 1) := by
      simp only [inv_pow, div_eq_mul_inv, one_mul, ← mul_inv, pow_add, pow_one]
      ring
    rw [heq]
    split_ifs
    · rw [zero_div]
      positivity
    · exact le_rfl
  have hle := Summable.tsum_le_tsum hpt htail_summable hbound_summable
  rw [tsum_mul_left, tsum_geometric_two' 1, mul_one] at hle
  rw [generalizedPolyadicNorm, ← hsplit, hhead, zero_add]
  exact hle

/-- If `generalizedPolyadicNorm B a < (1 / 2 : ℝ) ^ (n + 1)`, then `(B n : ℤ)` divides `a`. -/
theorem dvd_of_generalizedPolyadicNorm_lt (B : ℕ → ℕ+) {a : ℤ} {n : ℕ}
    (h : generalizedPolyadicNorm B a < (1 / 2 : ℝ) ^ (n + 1)) : (B n : ℤ) ∣ a := by
  by_contra hndvd
  have hterm :
      (1 / 2 : ℝ) ^ (n + 1) =
        (if (B n : ℤ) ∣ a then (0 : ℝ) else 1) / (2 : ℝ) ^ (n + 1) := by
    simp only [hndvd, ↓reduceIte, one_div, inv_pow]
  have hle :
      (1 / 2 : ℝ) ^ (n + 1) ≤ generalizedPolyadicNorm B a := by
    rw [hterm]
    exact (summable_generalizedPolyadicNorm B a).le_tsum n fun k _ ↦
      generalizedPolyadicNorm_term_nonneg B a k
  exact not_le_of_gt h hle

/-- Vanishing of `generalizedPolyadicNorm B a` implies `a = 0` when `B` is cofinal in an infinite
set `A ⊆ ℕ+`. -/
theorem generalizedPolyadicNorm_eq_zero_iff {A : Set ℕ+} {B : ℕ → ℕ+}
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) (a : ℤ) :
    generalizedPolyadicNorm B a = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ha ↦ ha ▸ generalizedPolyadicNorm_zero B⟩
  by_contra hne
  have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr hne
  obtain ⟨d, hdA, hgt⟩ := IsCDSet.exists_gt_of_infinite hAinf ⟨a.natAbs, hpos⟩
  obtain ⟨n, hdn⟩ := hB.exists_index_dvd hdA
  have hBn_dvd : (B n : ℤ) ∣ a := by
    refine dvd_of_generalizedPolyadicNorm_lt B ?_
    rw [h0]
    positivity
  have hd_dvd_a : (d : ℤ) ∣ a := (Int.natCast_dvd_natCast.mpr (PNat.dvd_iff.mp hdn)).trans hBn_dvd
  have hd_le : (d : ℕ) ≤ a.natAbs := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hd_dvd_a)
  exact not_lt_of_ge hd_le hgt

/-- For an infinite set `A ⊆ ℕ+` and a cofinal sequence `B` in `A`, `generalizedPolyadicNorm B`
is an arithmetic norm on `ℤ` (generalizing the CD-set hypothesis). -/
theorem isArithNorm_generalizedPolyadicNorm {A : Set ℕ+} {B : ℕ → ℕ+}
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    IsArithNorm (generalizedPolyadicNorm B) :=
  ⟨generalizedPolyadicNorm_nonneg B,
   generalizedPolyadicNorm_eq_zero_iff hAinf hB,
   generalizedPolyadicNorm_neg B,
   generalizedPolyadicNorm_add_le B,
   generalizedPolyadicNorm_mul_le B⟩

/-! ### Metric ring of integers and its completion -/

/-- Wrapper around `ℤ` carrying the `(A, B)`-adic metric ring structure. -/
@[ext]
structure PolyadicPreInt (A : Set ℕ+) (B : ℕ → ℕ+) (hA : IsCDSet A)
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) : Type where
  /-- The underlying integer. -/
  toInt : ℤ

namespace PolyadicPreInt

section Instances

variable {A : Set ℕ+} {B : ℕ → ℕ+} {hA : IsCDSet A} {hAinf : A.Infinite}
  {hB : IsCofinalSeq A B}

/-- Zero element of `PolyadicPreInt`. -/
instance : Zero (PolyadicPreInt A B hA hAinf hB) := ⟨⟨0⟩⟩
/-- Multiplicative identity of `PolyadicPreInt`. -/
instance : One (PolyadicPreInt A B hA hAinf hB) := ⟨⟨1⟩⟩
/-- Addition on `PolyadicPreInt`, induced from `ℤ`. -/
instance : Add (PolyadicPreInt A B hA hAinf hB) := ⟨fun x y ↦ ⟨x.toInt + y.toInt⟩⟩
/-- Additive negation on `PolyadicPreInt`, induced from `ℤ`. -/
instance : Neg (PolyadicPreInt A B hA hAinf hB) := ⟨fun x ↦ ⟨-x.toInt⟩⟩
/-- Subtraction on `PolyadicPreInt`, induced from `ℤ`. -/
instance : Sub (PolyadicPreInt A B hA hAinf hB) := ⟨fun x y ↦ ⟨x.toInt - y.toInt⟩⟩
/-- Multiplication on `PolyadicPreInt`, induced from `ℤ`. -/
instance : Mul (PolyadicPreInt A B hA hAinf hB) := ⟨fun x y ↦ ⟨x.toInt * y.toInt⟩⟩
/-- Canonical cast `ℕ → PolyadicPreInt`. -/
instance : NatCast (PolyadicPreInt A B hA hAinf hB) := ⟨fun n ↦ ⟨(n : ℤ)⟩⟩
/-- Canonical cast `ℤ → PolyadicPreInt`. -/
instance : IntCast (PolyadicPreInt A B hA hAinf hB) := ⟨fun n ↦ ⟨n⟩⟩

/-- `toInt` maps `0` to `0`. -/
@[simp]
theorem toInt_zero : (0 : PolyadicPreInt A B hA hAinf hB).toInt = 0 := rfl

/-- `toInt` maps `1` to `1`. -/
@[simp]
theorem toInt_one : (1 : PolyadicPreInt A B hA hAinf hB).toInt = 1 := rfl

/-- `toInt` commutes with addition. -/
@[simp]
theorem toInt_add (x y : PolyadicPreInt A B hA hAinf hB) :
    (x + y).toInt = x.toInt + y.toInt := rfl

/-- `toInt` commutes with negation. -/
@[simp]
theorem toInt_neg (x : PolyadicPreInt A B hA hAinf hB) :
    (-x).toInt = -x.toInt := rfl

/-- `toInt` commutes with subtraction. -/
@[simp]
theorem toInt_sub (x y : PolyadicPreInt A B hA hAinf hB) :
    (x - y).toInt = x.toInt - y.toInt := rfl

/-- `toInt` commutes with multiplication. -/
@[simp]
theorem toInt_mul (x y : PolyadicPreInt A B hA hAinf hB) :
    (x * y).toInt = x.toInt * y.toInt := rfl

/-- `toInt` maps natural number casts to `ℤ`. -/
@[simp]
theorem toInt_natCast (n : ℕ) :
    (n : PolyadicPreInt A B hA hAinf hB).toInt = n := rfl

/-- `toInt` maps integer casts to themselves. -/
@[simp]
theorem toInt_intCast (n : ℤ) :
    (n : PolyadicPreInt A B hA hAinf hB).toInt = n := rfl

/-- Commutative ring structure on `PolyadicPreInt`, pulled back from `ℤ` along `toInt`. -/
instance : CommRing (PolyadicPreInt A B hA hAinf hB) where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  nsmul n a := ⟨n • a.toInt⟩
  nsmul_zero a := by ext; change (0 : ℕ) • a.toInt = 0; simp
  nsmul_succ n a := by ext; change (n + 1) • a.toInt = n • a.toInt + a.toInt; simp [add_mul]
  zsmul n a := ⟨n • a.toInt⟩
  zsmul_zero' a := by ext; change (0 : ℤ) • a.toInt = 0; simp
  zsmul_succ' n a := by
    ext
    change ((n : ℤ) + 1) • a.toInt = (n : ℤ) • a.toInt + a.toInt
    simp [add_mul]
  zsmul_neg' n a := by
    ext
    change (Int.negSucc n) • a.toInt = -(((n : ℤ) + 1) • a.toInt)
    rw [Int.negSucc_eq, neg_smul]
  neg_add_cancel a := by ext; simp
  add_comm a b := by ext; simp [add_comm]
  sub_eq_add_neg a b := by ext; simp [sub_eq_add_neg]
  mul_assoc a b c := by ext; simp [mul_assoc]
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  zero_mul a := by ext; simp
  mul_zero a := by ext; simp
  left_distrib a b c := by ext; simp [mul_add]
  right_distrib a b c := by ext; simp [add_mul]
  mul_comm a b := by ext; simp [mul_comm]
  natCast_zero := by ext; simp
  natCast_succ n := by ext; simp
  intCast_ofNat n := by ext; simp
  intCast_negSucc n := by ext; simp [Int.negSucc_eq]

/-- Metric space structure on `PolyadicPreInt` with distance
`dist x y = generalizedPolyadicNorm B (x.toInt - y.toInt)`. -/
noncomputable instance : MetricSpace (PolyadicPreInt A B hA hAinf hB) where
  dist x y := generalizedPolyadicNorm B (x.toInt - y.toInt)
  dist_self x := by simp [generalizedPolyadicNorm_zero]
  dist_comm x y := by
    rw [← neg_sub x.toInt y.toInt, generalizedPolyadicNorm_neg]
  dist_triangle x y z := by
    rw [show x.toInt - z.toInt = (x.toInt - y.toInt) + (y.toInt - z.toInt) by ring]
    exact generalizedPolyadicNorm_add_le B _ _
  eq_of_dist_eq_zero {x y} h := by
    have h0 : x.toInt - y.toInt = 0 :=
      (generalizedPolyadicNorm_eq_zero_iff hAinf hB (x.toInt - y.toInt)).mp h
    exact PolyadicPreInt.ext (sub_eq_zero.mp h0)

/-- The distance on `PolyadicPreInt` is the generalized polyadic norm of the difference. -/
@[simp]
theorem dist_eq (x y : PolyadicPreInt A B hA hAinf hB) :
    dist x y = generalizedPolyadicNorm B (x.toInt - y.toInt) :=
  rfl

/-- `PolyadicPreInt` is a uniform additive group. -/
instance : IsUniformAddGroup (PolyadicPreInt A B hA hAinf hB) where
  uniformContinuous_sub := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {p q} hpq ↦ ?_⟩
    have h1 : dist p.1 q.1 < ε / 2 := (le_max_left _ _).trans_lt hpq
    have h2 : dist p.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt hpq
    simp only [dist_eq, toInt_sub] at h1 h2 ⊢
    rw [show (p.1.toInt - p.2.toInt) - (q.1.toInt - q.2.toInt) =
      (p.1.toInt - q.1.toInt) + (-(p.2.toInt - q.2.toInt)) by ring]
    calc
      generalizedPolyadicNorm B ((p.1.toInt - q.1.toInt) + (-(p.2.toInt - q.2.toInt)))
          ≤ generalizedPolyadicNorm B (p.1.toInt - q.1.toInt) +
              generalizedPolyadicNorm B (-(p.2.toInt - q.2.toInt)) :=
            generalizedPolyadicNorm_add_le B _ _
      _ = generalizedPolyadicNorm B (p.1.toInt - q.1.toInt) +
            generalizedPolyadicNorm B (p.2.toInt - q.2.toInt) := by
            rw [generalizedPolyadicNorm_neg]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- `PolyadicPreInt` is a topological ring. -/
instance : IsTopologicalRing (PolyadicPreInt A B hA hAinf hB) where
  continuous_mul := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hqp ↦ ?_⟩
    have h1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hqp
    have h2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hqp
    simp only [dist_eq, toInt_mul] at h1 h2 ⊢
    rw [show q.1.toInt * q.2.toInt - p.1.toInt * p.2.toInt =
      q.1.toInt * (q.2.toInt - p.2.toInt) + p.2.toInt * (q.1.toInt - p.1.toInt) by ring]
    calc
      generalizedPolyadicNorm B
          (q.1.toInt * (q.2.toInt - p.2.toInt) + p.2.toInt * (q.1.toInt - p.1.toInt))
          ≤ generalizedPolyadicNorm B (q.1.toInt * (q.2.toInt - p.2.toInt)) +
              generalizedPolyadicNorm B (p.2.toInt * (q.1.toInt - p.1.toInt)) :=
            generalizedPolyadicNorm_add_le B _ _
      _ ≤ generalizedPolyadicNorm B (q.2.toInt - p.2.toInt) +
            generalizedPolyadicNorm B (q.1.toInt - p.1.toInt) :=
            add_le_add (generalizedPolyadicNorm_mul_le B _ _)
              (generalizedPolyadicNorm_mul_le B _ _)
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

end Instances

end PolyadicPreInt

/-- The ring of generalized polyadic integers associated to `(A, B)`, defined as the uniform
completion of `PolyadicPreInt A B hA hAinf hB`. -/
abbrev GeneralizedPolyadicInt (A : Set ℕ+) (B : ℕ → ℕ+) (hA : IsCDSet A)
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) : Type :=
  UniformSpace.Completion (PolyadicPreInt A B hA hAinf hB)

private theorem prod_pnat_pos (B : ℕ → ℕ+) (N : ℕ) :
    0 < ∏ k ∈ Finset.range N, (B k : ℕ) :=
  Finset.prod_pos fun k _ ↦ (B k).pos

private theorem dvd_prod_pnat_of_lt (B : ℕ → ℕ+) {N k : ℕ} (hk : k < N) :
    (B k : ℤ) ∣ ((∏ i ∈ Finset.range N, (B i : ℕ) : ℕ) : ℤ) := by
  exact_mod_cast Finset.dvd_prod_of_mem (fun i ↦ (B i : ℕ)) (Finset.mem_range.mpr hk)

/-- The pre-completion metric ring `PolyadicPreInt` is totally bounded. -/
theorem totallyBounded_polyadicPreInt (A : Set ℕ+) (B : ℕ → ℕ+) (hA : IsCDSet A)
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    TotallyBounded (Set.univ : Set (PolyadicPreInt A B hA hAinf hB)) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  let M : ℕ := ∏ k ∈ Finset.range N, (B k : ℕ)
  have hM : 0 < M := prod_pnat_pos B N
  have hMz : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  let t : Finset (PolyadicPreInt A B hA hAinf hB) :=
    (Finset.range M).image fun r : ℕ ↦ ⟨(r : ℤ)⟩
  refine ⟨(t : Set (PolyadicPreInt A B hA hAinf hB)), t.finite_toSet, fun x _ ↦ ?_⟩
  let rInt : ℤ := x.toInt % (M : ℤ)
  have hr0 : 0 ≤ rInt := Int.emod_nonneg x.toInt hMz.ne'
  have hrLt : rInt < (M : ℤ) := Int.emod_lt_of_pos x.toInt hMz
  have hmem : (⟨rInt⟩ : PolyadicPreInt A B hA hAinf hB) ∈ (t : Set _) := by
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨rInt.toNat, Finset.mem_range.mpr ?_, ?_⟩
    · exact_mod_cast (Int.toNat_of_nonneg hr0).symm ▸ hrLt
    · ext
      exact Int.toNat_of_nonneg hr0
  refine Set.mem_iUnion₂.mpr ⟨⟨rInt⟩, hmem, ?_⟩
  rw [Metric.mem_ball, PolyadicPreInt.dist_eq]
  have hdvd : ∀ k < N, (B k : ℤ) ∣ (x.toInt - rInt) := by
    intro k hk
    have hM_dvd : (M : ℤ) ∣ (x.toInt - rInt) := by
      refine ⟨x.toInt / (M : ℤ), ?_⟩
      have hdiv := Int.emod_add_mul_ediv x.toInt (M : ℤ)
      linarith
    exact (dvd_prod_pnat_of_lt B hk).trans hM_dvd
  exact (generalizedPolyadicNorm_le_pow_of_forall_dvd B hdvd).trans_lt hN

/-- Every generalized polyadic integer ring is compact. -/
instance compactSpace_generalizedPolyadicInt (A : Set ℕ+) (B : ℕ → ℕ+) (hA : IsCDSet A)
    (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    CompactSpace (GeneralizedPolyadicInt A B hA hAinf hB) := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isComplete_univ⟩
  have himg :
      TotallyBounded
        (((↑) : PolyadicPreInt A B hA hAinf hB → GeneralizedPolyadicInt A B hA hAinf hB) ''
          Set.univ) :=
    (totallyBounded_polyadicPreInt A B hA hAinf hB).image
      UniformSpace.Completion.coe_isometry.uniformContinuous
  have hcl :
      closure
        (((↑) : PolyadicPreInt A B hA hAinf hB → GeneralizedPolyadicInt A B hA hAinf hB) ''
          Set.univ) = Set.univ := by
    rw [Set.image_univ]
    exact UniformSpace.Completion.denseRange_coe.closure_range
  rw [← hcl]
  exact himg.closure

/-- The canonical cast from `ℕ+` into `GeneralizedPolyadicInt` is injective. -/
theorem injective_pnatCast_generalizedPolyadicInt (A : Set ℕ+) (B : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    Function.Injective
      (fun n : ℕ+ ↦ ((n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB)) := by
  intro m n hmn
  dsimp only at hmn
  rw [← map_natCast (UniformSpace.Completion.coeRingHom :
    PolyadicPreInt A B hA hAinf hB →+* GeneralizedPolyadicInt A B hA hAinf hB) (m : ℕ),
    ← map_natCast (UniformSpace.Completion.coeRingHom :
    PolyadicPreInt A B hA hAinf hB →+* GeneralizedPolyadicInt A B hA hAinf hB) (n : ℕ)] at hmn
  have h1 :
      (((m : ℕ) : PolyadicPreInt A B hA hAinf hB) :
        GeneralizedPolyadicInt A B hA hAinf hB) =
      (((n : ℕ) : PolyadicPreInt A B hA hAinf hB) :
        GeneralizedPolyadicInt A B hA hAinf hB) := hmn
  have h2 := congrArg PolyadicPreInt.toInt (UniformSpace.Completion.coe_inj.mp h1)
  simp only [PolyadicPreInt.toInt_natCast, Int.natCast_inj] at h2
  exact PNat.coe_inj.mp h2

/-- The positive integers form a dense subset of `GeneralizedPolyadicInt`. -/
theorem denseRange_pnatCast_generalizedPolyadicInt (A : Set ℕ+) (B : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    DenseRange (fun n : ℕ+ ↦ ((n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB)) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨a, ha⟩ :=
    Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe
      (α := PolyadicPreInt A B hA hAinf hB)) x (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  let M : ℕ := ∏ k ∈ Finset.range N, (B k : ℕ)
  have hM : 0 < M := prod_pnat_pos B N
  let shift : ℤ := (a.toInt.natAbs + 1 : ℤ) * (M : ℤ)
  have hpos : 0 < a.toInt + shift := by
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
    have h1 : (a.toInt.natAbs + 1 : ℤ) ≤ shift := by
      calc
        (a.toInt.natAbs + 1 : ℤ) = (a.toInt.natAbs + 1 : ℤ) * 1 := (mul_one _).symm
        _ ≤ (a.toInt.natAbs + 1 : ℤ) * (M : ℤ) :=
          mul_le_mul_of_nonneg_left hM1 (by positivity)
    linarith [neg_abs_le a.toInt,
      show |a.toInt| = (a.toInt.natAbs : ℤ) from Int.abs_eq_natAbs a.toInt]
  let n : ℕ+ := ⟨(a.toInt + shift).toNat, Nat.pos_of_ne_zero (by
    intro hz
    have := Int.toNat_of_nonneg hpos.le
    omega)⟩
  have hn_int : (n : ℤ) = a.toInt + shift := Int.toNat_of_nonneg hpos.le
  refine ⟨n, ?_⟩
  have hcoe :
      ((n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB) =
        (((⟨(n : ℤ)⟩ : PolyadicPreInt A B hA hAinf hB) :
          GeneralizedPolyadicInt A B hA hAinf hB)) := by
    rw [← map_natCast (UniformSpace.Completion.coeRingHom :
      PolyadicPreInt A B hA hAinf hB →+* GeneralizedPolyadicInt A B hA hAinf hB) (n : ℕ)]
    rfl
  rw [hcoe]
  have hdvd : ∀ k < N, (B k : ℤ) ∣ ((n : ℤ) - a.toInt) := by
    intro k hk
    rw [hn_int, add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_prod_pnat_of_lt B hk) _
  have hdist_na :
      dist (((⟨(n : ℤ)⟩ : PolyadicPreInt A B hA hAinf hB) :
          GeneralizedPolyadicInt A B hA hAinf hB))
        (a : GeneralizedPolyadicInt A B hA hAinf hB) < ε / 2 := by
    rw [UniformSpace.Completion.dist_eq, PolyadicPreInt.dist_eq]
    exact (generalizedPolyadicNorm_le_pow_of_forall_dvd B hdvd).trans_lt hN
  have hax : dist (a : GeneralizedPolyadicInt A B hA hAinf hB) x < ε / 2 := by
    rw [dist_comm]
    exact ha
  have han :
      dist (((⟨(n : ℤ)⟩ : PolyadicPreInt A B hA hAinf hB) :
          GeneralizedPolyadicInt A B hA hAinf hB)) x ≤
        dist (((⟨(n : ℤ)⟩ : PolyadicPreInt A B hA hAinf hB) :
            GeneralizedPolyadicInt A B hA hAinf hB))
          (a : GeneralizedPolyadicInt A B hA hAinf hB) +
          dist (a : GeneralizedPolyadicInt A B hA hAinf hB) x :=
    dist_triangle _ _ _
  rw [dist_comm x _]
  linarith

/-- The integers form a dense subset of `GeneralizedPolyadicInt`. -/
theorem denseRange_intCast_generalizedPolyadicInt (A : Set ℕ+) (B : ℕ → ℕ+)
    (hA : IsCDSet A) (hAinf : A.Infinite) (hB : IsCofinalSeq A B) :
    DenseRange (Int.cast : ℤ → GeneralizedPolyadicInt A B hA hAinf hB) := by
  have hsub :
      Set.range (fun n : ℕ+ ↦ ((n : ℕ) : GeneralizedPolyadicInt A B hA hAinf hB)) ⊆
        Set.range (Int.cast : ℤ → GeneralizedPolyadicInt A B hA hAinf hB) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp⟩
  rw [denseRange_iff_closure_range]
  exact Set.univ_subset_iff.mp
    ((denseRange_pnatCast_generalizedPolyadicInt A B hA hAinf hB).closure_range ▸
      closure_mono hsub)

/-! ### Special case 1: the ring of polyadic integers -/

/-- The set `Set.univ : Set ℕ+` of all positive integers is a CD-set. -/
theorem isCDSet_univ : IsCDSet (Set.univ : Set ℕ+) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The set `Set.univ : Set ℕ+` is infinite. -/
theorem infinite_univ_pnat : (Set.univ : Set ℕ+).Infinite :=
  Set.infinite_univ

/-- The factorial sequence `n ↦ (n + 1)!` on `ℕ`. -/
@[expose] def factorialSeq (n : ℕ) : ℕ+ :=
  ⟨Nat.factorial (n + 1), Nat.factorial_pos (n + 1)⟩

/-- Value of `factorialSeq` as a natural number. -/
@[simp]
theorem coe_factorialSeq (n : ℕ) : (factorialSeq n : ℕ) = Nat.factorial (n + 1) :=
  rfl

/-- The factorial sequence is cofinal in `Set.univ : Set ℕ+`. -/
theorem isCofinalSeq_factorial : IsCofinalSeq (Set.univ : Set ℕ+) factorialSeq := by
  refine ⟨fun _ ↦ trivial, fun d _ ↦ ⟨(d : ℕ), fun n hn ↦ ?_⟩⟩
  rw [PNat.dvd_iff, coe_factorialSeq]
  exact Nat.dvd_factorial d.pos (by omega)

/-- The ring of polyadic integers, defined as the generalized polyadic completion for
`A = ℕ+` and `B n = Nat.factorial (n + 1)`. -/
abbrev PolyadicIntegers : Type :=
  GeneralizedPolyadicInt Set.univ factorialSeq
    isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial

private noncomputable def preToZHat :
    PolyadicPreInt Set.univ factorialSeq isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial →+*
      Additive TauCeti.zHat.{0} where
  toFun x := (x.toInt : Additive TauCeti.zHat.{0})
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

private theorem continuous_preToZHat : Continuous preToZHat := by
  rw [TauCeti.zHat.continuous_iff_forall_continuous_toZMod]
  intro n
  rw [continuous_def]
  intro s _
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨(1 / 2 : ℝ) ^ (n : ℕ), by positivity, fun y hy ↦ ?_⟩
  have hnorm :
      generalizedPolyadicNorm factorialSeq (y.toInt - x.toInt) <
        (1 / 2 : ℝ) ^ (((n : ℕ) - 1) + 1) := by
    rw [Metric.mem_ball, PolyadicPreInt.dist_eq] at hy
    have hnat : ((n : ℕ) - 1) + 1 = (n : ℕ) := Nat.sub_add_cancel n.pos
    simpa only [hnat] using hy
  have hfac : (factorialSeq ((n : ℕ) - 1) : ℤ) ∣ (y.toInt - x.toInt) :=
    dvd_of_generalizedPolyadicNorm_lt factorialSeq hnorm
  have hndvd : (n : ℤ) ∣ (y.toInt - x.toInt) := by
    have hnfac : (n : ℕ) ∣ (factorialSeq ((n : ℕ) - 1) : ℕ) := by
      rw [coe_factorialSeq, Nat.sub_add_cancel n.pos]
      exact Nat.dvd_factorial n.pos le_rfl
    exact (Int.natCast_dvd_natCast.mpr hnfac).trans hfac
  have hmod :
      TauCeti.zHat.toZMod n (preToZHat y) = TauCeti.zHat.toZMod n (preToZHat x) := by
    simp only [preToZHat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_intCast]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub y.toInt x.toInt n).mpr (dvd_sub_comm.mp hndvd)
  simpa [Set.mem_preimage, hmod] using hx

private noncomputable def toZHat : PolyadicIntegers →+* Additive TauCeti.zHat.{0} :=
  let _ : UniformSpace (Additive TauCeti.zHat.{0}) :=
    IsTopologicalAddGroup.rightUniformSpace (Additive TauCeti.zHat.{0})
  have _ : IsUniformAddGroup (Additive TauCeti.zHat.{0}) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (Additive TauCeti.zHat.{0}) := complete_of_compact
  UniformSpace.Completion.extensionHom preToZHat continuous_preToZHat

private theorem continuous_toZHat : Continuous toZHat := by
  let _ : UniformSpace (Additive TauCeti.zHat.{0}) :=
    IsTopologicalAddGroup.rightUniformSpace (Additive TauCeti.zHat.{0})
  have _ : IsUniformAddGroup (Additive TauCeti.zHat.{0}) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (Additive TauCeti.zHat.{0}) := complete_of_compact
  change Continuous (UniformSpace.Completion.extension preToZHat)
  exact UniformSpace.Completion.continuous_extension

private theorem surjective_of_continuous_intCast
    {R S : Type*} [Ring R] [Ring S] [TopologicalSpace R] [TopologicalSpace S]
    [CompactSpace R] [T2Space S] (f : R →+* S) (hf : Continuous f)
    (hdense : DenseRange (Int.cast : ℤ → S)) : Function.Surjective f := by
  have hclosed : IsClosed (Set.range f) := (isCompact_range hf).isClosed
  have hsub : Set.range (Int.cast : ℤ → S) ⊆ Set.range f := by
    rintro _ ⟨k, rfl⟩
    exact ⟨(k : R), map_intCast f k⟩
  have huni : Set.range f = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    rw [← hclosed.closure_eq]
    have hy : y ∈ closure (Set.range (Int.cast : ℤ → S)) := by
      rw [hdense.closure_range]
      trivial
    exact closure_mono hsub hy
  exact Set.range_eq_univ.mp huni

private theorem surjective_toZHat : Function.Surjective toZHat :=
  surjective_of_continuous_intCast toZHat continuous_toZHat TauCeti.zHat.denseRange_intCast

private theorem injective_toZHat : Function.Injective toZHat := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine le_trans (le_of_lt ?_) hn.le
  let m : ℕ+ := factorialSeq n
  have hcont : Continuous ((TauCeti.zHat.toZMod m).comp toZHat) :=
    (TauCeti.zHat.continuous_toZMod m).comp continuous_toZHat
  have hmem : x ∈ ((TauCeti.zHat.toZMod m).comp toZHat) ⁻¹' {0} := by
    simp [hx]
  have hopen : IsOpen (((TauCeti.zHat.toZMod m).comp toZHat) ⁻¹' {0}) :=
    (isOpen_discrete _).preimage hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hmem
  let η : ℝ := min δ ((1 / 2 : ℝ) ^ (n + 1))
  have hη : 0 < η := lt_min hδ (by positivity)
  obtain ⟨a, ha⟩ :=
    Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe
      (α := PolyadicPreInt Set.univ factorialSeq
        isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial)) x η hη
  have ha_ball : (a : PolyadicIntegers) ∈ ((TauCeti.zHat.toZMod m).comp toZHat) ⁻¹' {0} :=
    hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_lt_of_le ha (min_le_left _ _)))
  have hmod0 : (a.toInt : ZMod m) = 0 := by
    have hcoe : (a : PolyadicIntegers) = ((a.toInt : ℤ) : PolyadicIntegers) := by
      rw [← map_intCast (UniformSpace.Completion.coeRingHom :
        PolyadicPreInt Set.univ factorialSeq
          isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial →+* PolyadicIntegers) a.toInt]
      rfl
    have h1 := Set.mem_preimage.mp ha_ball
    rw [Set.mem_singleton_iff, RingHom.comp_apply, hcoe, map_intCast, map_intCast] at h1
    exact h1
  have hm_dvd : (m : ℤ) ∣ a.toInt := (ZMod.intCast_zmod_eq_zero_iff_dvd a.toInt m).mp hmod0
  have hforall : ∀ k < n + 1, (factorialSeq k : ℤ) ∣ a.toInt := by
    intro k hk
    have hfac : (factorialSeq k : ℕ) ∣ (m : ℕ) := by
      rw [coe_factorialSeq, show (m : ℕ) = Nat.factorial (n + 1) from rfl]
      exact Nat.factorial_dvd_factorial (Nat.succ_le_succ (Nat.lt_succ_iff.mp hk))
    exact (Int.natCast_dvd_natCast.mpr hfac).trans hm_dvd
  have ha_dist : dist (a : PolyadicIntegers) 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have h0 : (0 : PolyadicIntegers) =
        ((0 : PolyadicPreInt Set.univ factorialSeq
          isCDSet_univ infinite_univ_pnat isCofinalSeq_factorial) : PolyadicIntegers) := rfl
    rw [h0, UniformSpace.Completion.dist_eq, PolyadicPreInt.dist_eq,
      PolyadicPreInt.toInt_zero, sub_zero]
    exact generalizedPolyadicNorm_le_pow_of_forall_dvd factorialSeq hforall
  have hxa : dist x (a : PolyadicIntegers) < (1 / 2 : ℝ) ^ (n + 1) :=
    lt_of_lt_of_le ha (min_le_right _ _)
  calc
    dist x 0 ≤ dist x (a : PolyadicIntegers) + dist (a : PolyadicIntegers) 0 :=
      dist_triangle _ _ _
    _ < (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) :=
      add_lt_add_of_lt_of_le hxa ha_dist
    _ = (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      ring

/-- The ring of polyadic integers is isomorphic as a commutative ring to
`Additive TauCeti.zHat.{0}`, preserving `Int.cast`. -/
noncomputable def polyadicIntegersRingEquivZHat :
    PolyadicIntegers ≃+* Additive TauCeti.zHat.{0} :=
  RingEquiv.ofBijective toZHat ⟨injective_toZHat, surjective_toZHat⟩

/-- `polyadicIntegersRingEquivZHat` preserves integer casts. -/
theorem polyadicIntegersRingEquivZHat_intCast (k : ℤ) :
    polyadicIntegersRingEquivZHat (k : PolyadicIntegers) = (k : Additive TauCeti.zHat.{0}) :=
  map_intCast polyadicIntegersRingEquivZHat k

/-- The ring isomorphism `polyadicIntegersRingEquivZHat` is a homeomorphism. -/
theorem isHomeomorph_polyadicIntegersRingEquivZHat :
    IsHomeomorph polyadicIntegersRingEquivZHat := by
  refine isHomeomorph_iff_continuous_bijective.mpr
    ⟨?_, polyadicIntegersRingEquivZHat.bijective⟩
  have hfun :
      (polyadicIntegersRingEquivZHat : PolyadicIntegers → Additive TauCeti.zHat.{0}) = toZHat :=
    rfl
  rw [hfun]
  exact continuous_toZHat

/-! ### Special case 2: the ring of `p`-adic integers -/

/-- The set `{p ^ k | k : ℕ}` viewed as a subset of `ℕ+`. -/
@[expose] def padicCDSet (p : ℕ) : Set ℕ+ :=
  {n | ∃ k : ℕ, (n : ℕ) = p ^ k}

/-- Unfolding lemma for `padicCDSet`. -/
theorem padicCDSet_def (p : ℕ) : padicCDSet p = {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = p ^ k} :=
  rfl

/-- Membership in `padicCDSet p` means `(n : ℕ) = p ^ k` for some `k : ℕ`. -/
@[simp, grind =]
theorem mem_padicCDSet_iff {p : ℕ} {n : ℕ+} :
    n ∈ padicCDSet p ↔ ∃ k : ℕ, (n : ℕ) = p ^ k :=
  Iff.rfl

/-- For a prime `p`, `padicCDSet p` is closed to divisibility. -/
theorem isCDSet_padicCDSet (p : ℕ) [Fact p.Prime] : IsCDSet (padicCDSet p) := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨0, by simp⟩, ?_, ?_⟩
  · rintro m d ⟨k, hk⟩ hd
    have hdk : (d : ℕ) ∣ p ^ k := hk ▸ PNat.dvd_iff.mp hd
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdk
    exact ⟨j, hj⟩
  · rintro m₁ m₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨max k₁ k₂, ?_⟩
    rw [PNat.lcm_coe, hk₁, hk₂]
    rcases le_total k₁ k₂ with h | h
    · rw [max_eq_right h, Nat.lcm_eq_right (Nat.pow_dvd_pow p h)]
    · rw [max_eq_left h, Nat.lcm_eq_left (Nat.pow_dvd_pow p h)]

/-- For a prime `p`, `padicCDSet p` is infinite. -/
theorem infinite_padicCDSet (p : ℕ) [Fact p.Prime] : (padicCDSet p).Infinite := by
  have hp : p.Prime := Fact.out
  let f : ℕ → ℕ+ := fun k ↦ ⟨p ^ k, pow_pos hp.pos k⟩
  have hf : Function.Injective f := fun i j hij ↦
    Nat.pow_right_injective hp.one_lt (congrArg Subtype.val hij)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hf)
  rintro _ ⟨k, rfl⟩
  exact ⟨k, rfl⟩

/-- The sequence `n ↦ p ^ n` in `ℕ+` for a prime `p`. -/
@[expose] def primePowSeq (p : ℕ) [Fact p.Prime] (n : ℕ) : ℕ+ :=
  ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n⟩

/-- Value of `primePowSeq` as a natural number. -/
@[simp]
theorem coe_primePowSeq (p : ℕ) [Fact p.Prime] (n : ℕ) : (primePowSeq p n : ℕ) = p ^ n :=
  rfl

/-- The sequence `n ↦ p ^ n` is cofinal in `padicCDSet p`. -/
theorem isCofinalSeq_primePow (p : ℕ) [Fact p.Prime] :
    IsCofinalSeq (padicCDSet p) (primePowSeq p) := by
  refine ⟨fun n ↦ ⟨n, rfl⟩, fun d ⟨k, hk⟩ ↦ ⟨k, fun n hn ↦ ?_⟩⟩
  rw [PNat.dvd_iff, hk, coe_primePowSeq]
  exact Nat.pow_dvd_pow p hn.le

private noncomputable def preToPadic (p : ℕ) [Fact p.Prime] :
    PolyadicPreInt (padicCDSet p) (primePowSeq p)
      (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p) →+* ℤ_[p] where
  toFun x := (x.toInt : ℤ_[p])
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

private theorem continuous_preToPadic (p : ℕ) [Fact p.Prime] :
    Continuous (preToPadic p) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity, fun y hy ↦ ?_⟩
  have hdvd : (p : ℤ) ^ n ∣ (y.toInt - x.toInt) := by
    rw [PolyadicPreInt.dist_eq] at hy
    have h := dvd_of_generalizedPolyadicNorm_lt (primePowSeq p) hy
    rwa [coe_primePowSeq, Nat.cast_pow] at h
  have hnorm : ‖((y.toInt - x.toInt : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (- (n : ℤ)) :=
    PadicInt.norm_int_le_pow_iff_dvd.mpr hdvd
  have hdist : dist (preToPadic p y) (preToPadic p x) =
      ‖((y.toInt - x.toInt : ℤ) : ℤ_[p])‖ := by
    rw [dist_eq_norm]
    change ‖(y.toInt : ℤ_[p]) - (x.toInt : ℤ_[p])‖ = ‖((y.toInt - x.toInt : ℤ) : ℤ_[p])‖
    rw [Int.cast_sub]
  rw [hdist]
  exact hnorm.trans_lt hn

private noncomputable def toPadic (p : ℕ) [Fact p.Prime] :
    GeneralizedPolyadicInt (padicCDSet p) (primePowSeq p)
      (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p) →+* ℤ_[p] :=
  UniformSpace.Completion.extensionHom (preToPadic p) (continuous_preToPadic p)

private theorem continuous_toPadic (p : ℕ) [Fact p.Prime] : Continuous (toPadic p) := by
  change Continuous (UniformSpace.Completion.extension (preToPadic p))
  exact UniformSpace.Completion.continuous_extension

private theorem surjective_toPadic (p : ℕ) [Fact p.Prime] : Function.Surjective (toPadic p) :=
  surjective_of_continuous_intCast (toPadic p) (continuous_toPadic p) PadicInt.denseRange_intCast

private theorem injective_toPadic (p : ℕ) [Fact p.Prime] : Function.Injective (toPadic p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine le_trans (le_of_lt ?_) hn.le
  let P := PolyadicPreInt (padicCDSet p) (primePowSeq p)
    (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpow : (0 : ℝ) < (p : ℝ) ^ (- (n : ℤ)) := zpow_pos hp_pos (-(n : ℤ))
  have hmem : x ∈ toPadic p ⁻¹' Metric.ball 0 ((p : ℝ) ^ (- (n : ℤ))) := by
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hx, norm_zero]
    exact hpow
  have hopen : IsOpen (toPadic p ⁻¹' Metric.ball 0 ((p : ℝ) ^ (- (n : ℤ)))) :=
    Metric.isOpen_ball.preimage (continuous_toPadic p)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hmem
  let η : ℝ := min δ ((1 / 2 : ℝ) ^ (n + 1))
  have hη : 0 < η := lt_min hδ (by positivity)
  obtain ⟨a, ha⟩ :=
    Metric.denseRange_iff.mp (UniformSpace.Completion.denseRange_coe (α := P)) x η hη
  have ha_ball :
      (a : UniformSpace.Completion P) ∈ toPadic p ⁻¹' Metric.ball 0 ((p : ℝ) ^ (- (n : ℤ))) :=
    hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_lt_of_le ha (min_le_left _ _)))
  have hnorm_a : ‖(a.toInt : ℤ_[p])‖ < (p : ℝ) ^ (- (n : ℤ)) := by
    have hcoe : toPadic p (a : UniformSpace.Completion P) = (a.toInt : ℤ_[p]) :=
      UniformSpace.Completion.extensionHom_coe (preToPadic p) (continuous_preToPadic p) a
    have ha_ball' : dist (toPadic p (a : UniformSpace.Completion P)) 0 < (p : ℝ) ^ (- (n : ℤ)) :=
      ha_ball
    rwa [hcoe, dist_zero_right] at ha_ball'
  have hp_dvd : (p : ℤ) ^ n ∣ a.toInt := by
    rw [← PadicInt.norm_int_le_pow_iff_dvd]
    exact hnorm_a.le
  have hforall : ∀ k < n + 1, (primePowSeq p k : ℤ) ∣ a.toInt := by
    intro k hk
    have hk_dvd : (p : ℤ) ^ k ∣ (p : ℤ) ^ n := pow_dvd_pow (p : ℤ) (Nat.lt_succ_iff.mp hk)
    rw [coe_primePowSeq, Nat.cast_pow]
    exact hk_dvd.trans hp_dvd
  have ha_dist : dist (a : UniformSpace.Completion P) 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have h0 : (0 : UniformSpace.Completion P) = ((0 : P) : UniformSpace.Completion P) := rfl
    rw [h0, UniformSpace.Completion.dist_eq, PolyadicPreInt.dist_eq,
      PolyadicPreInt.toInt_zero, sub_zero]
    exact generalizedPolyadicNorm_le_pow_of_forall_dvd (primePowSeq p) hforall
  have hxa : dist x (a : UniformSpace.Completion P) < (1 / 2 : ℝ) ^ (n + 1) :=
    lt_of_lt_of_le ha (min_le_right _ _)
  calc
    dist x 0 ≤ dist x (a : UniformSpace.Completion P) + dist (a : UniformSpace.Completion P) 0 :=
      dist_triangle _ _ _
    _ < (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) :=
      add_lt_add_of_lt_of_le hxa ha_dist
    _ = (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      ring

/-- For a prime `p`, the completion of `ℤ` under the `p`-adic generalized polyadic norm is
isomorphic as a commutative ring to `ℤ_[p]`, preserving `Int.cast`. -/
noncomputable def padicCompletionRingEquivPadicInt (p : ℕ) [Fact p.Prime] :
    GeneralizedPolyadicInt (padicCDSet p) (primePowSeq p)
      (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p) ≃+* ℤ_[p] :=
  RingEquiv.ofBijective (toPadic p) ⟨injective_toPadic p, surjective_toPadic p⟩

/-- `padicCompletionRingEquivPadicInt` preserves integer casts. -/
theorem padicCompletionRingEquivPadicInt_intCast (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicCompletionRingEquivPadicInt p (k : GeneralizedPolyadicInt (padicCDSet p) (primePowSeq p)
      (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p)) = (k : ℤ_[p]) :=
  map_intCast (padicCompletionRingEquivPadicInt p) k

/-- The ring isomorphism `padicCompletionRingEquivPadicInt` is a homeomorphism. -/
theorem isHomeomorph_padicCompletionRingEquivPadicInt (p : ℕ) [Fact p.Prime] :
    IsHomeomorph (padicCompletionRingEquivPadicInt p) := by
  refine isHomeomorph_iff_continuous_bijective.mpr
    ⟨?_, (padicCompletionRingEquivPadicInt p).bijective⟩
  have hfun :
      (padicCompletionRingEquivPadicInt p :
        GeneralizedPolyadicInt (padicCDSet p) (primePowSeq p)
          (isCDSet_padicCDSet p) (infinite_padicCDSet p) (isCofinalSeq_primePow p) → ℤ_[p]) =
        toPadic p :=
    rfl
  rw [hfun]
  exact continuous_toPadic p

end Papers.arxiv_1512_05694

end
