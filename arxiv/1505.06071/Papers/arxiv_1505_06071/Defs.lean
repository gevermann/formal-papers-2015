module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meenu Goyal, P. N. Agrawal, "Bivaraiate
   Generalized Baskakov Kantorovich Operators", arXiv:1505.06071,
   https://arxiv.org/abs/1505.06071. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Real

/-!
# Definitions for Bivariate Generalized Baskakov-Kantorovich Operators

This module defines the univariate and bivariate generalized Baskakov-Kantorovich operators
$K_n^a$ and $K_{n_1,n_2}^a$, the polynomial weights $\omega_\gamma(x) = (1 + x^\gamma)^{-1}$ and
$\omega_{\gamma_1,\gamma_2}(x,y) = \omega_{\gamma_1}(x)\omega_{\gamma_2}(y)$ on
$I = [0,\infty) \times [0,\infty)$, the polynomial weighted function spaces
$C_{\gamma_1,\gamma_2}(I)$ and $C_{\gamma_1,\gamma_2}^m(I)$ ($m = 1, 2, 3$), the weighted
supremum norm $\|\cdot\|_{\gamma_1,\gamma_2}$ and weighted modulus of continuity
$\omega(f, C_{\gamma_1,\gamma_2}; t, s)$, the bounded uniformly continuous spaces $C_B(I)$ and
$C_B^2(I)$ with Peetre's $K$-functional $\mathcal{K}(f; \delta)$ and first/second-order moduli of
continuity, and the Steklov averaging operator $f_{h,\delta}$.

## Main declarations

* `Papers.arxiv_1505_06071.pochhammerNat`: rising factorial $(n)_i = n(n+1)\cdots(n+i-1)$.
* `Papers.arxiv_1505_06071.baskakovPoly`: generalized Baskakov polynomial
  $P_k(n,a) = \sum_{i=0}^k \binom{k}{i} (n)_i a^{k-i}$.
* `Papers.arxiv_1505_06071.baskakovWeight1D` / `baskakovWeight2D`: generalized Baskakov basis
  weights $W_{n,k}^a(x)$ and $W_{n_1,n_2,k_1,k_2}^a(x,y)$.
* `Papers.arxiv_1505_06071.baskakovKantorovich1D` / `baskakovKantorovich2D`: generalized
  Baskakov-Kantorovich operators $K_n^a(f; x)$ and $K_{n_1,n_2}^a(f; x, y)$.
* `Papers.arxiv_1505_06071.weight1D` / `weight2D`: polynomial weights $\omega_\gamma(x)$ and
  $\omega_{\gamma_1,\gamma_2}(x,y)$.
* `Papers.arxiv_1505_06071.IsWeightedContinuous` / `weightedNorm` / `weightedModulus`:
  polynomial weighted space $C_{\gamma_1,\gamma_2}(I)$, norm $\|\cdot\|_{\gamma_1,\gamma_2}$, and
  modulus of continuity $\omega(f, C_{\gamma_1,\gamma_2}; t, s)$.
* `Papers.arxiv_1505_06071.IsWeightedC1` / `IsWeightedC2` / `IsWeightedC3`: smooth weighted
  spaces $C_{\gamma_1,\gamma_2}^m(I)$ for $m = 1, 2, 3$.
* `Papers.arxiv_1505_06071.IsBoundedUniformContinuous` / `IsCB2` / `peetreKFunctional`:
  bounded uniformly continuous spaces $C_B(I)$, $C_B^2(I)$, and Peetre's $K$-functional
  $\mathcal{K}(f; \delta)$.
* `Papers.arxiv_1505_06071.steklovAverage2D`: bivariate Steklov average $f_{h,\delta}$.

## Source correspondence

* `main.tex`, lines 57--75: equation (1.1) (`\label{e1}`, $K_n^a$).
* `main.tex`, lines 94--134: equations (2.1) (`\label{e8}`, $K_{n_1,n_2}^a$), (2.2) (`\label{p1}`,
  tensor factorization), (2.3) (`\label{m1}`, $\|\cdot\|_{\gamma_1,\gamma_2}$), (2.4)
  (`\label{m2}`, $\omega(f, C_{\gamma_1,\gamma_2}; t, s)$), and $C_{\gamma_1,\gamma_2}^m(I)$.
* `main.tex`, lines 136--192: $u_{n,r}^a(x)$, $e_{i,j}$, $\phi(x) = \sqrt{x(1+x)}$, and
  $\delta_n^a(x)$.
* `main.tex`, lines 239--282: $C_B(I)$, $C_B^2(I)$, $\mathcal{K}(f;\delta)$,
  $\omega_2(f;\sqrt{\delta})$, $\omega(f;\delta)$, $\omega_b(f;\delta)$, $\omega_c(f;\delta)$,
  $M_{n_1,n_2}(x,y)$, and equation (4.2) (`\label{pk1}`, $\overline{K}_{n_1,n_2}^a$).
* `main.tex`, lines 431--435: equation (4.12) (`\label{p4}`, $f_{h,\delta}$).

## Formalization notes

* In `main.tex` line 58, the binomial coefficient inside $P_k(n,a)$ is printed as $\binom{n}{k}$
  instead of $\binom{k}{i}$, and in line 111 the factors inside $W_{n_1,n_2,k_1,k_2}^a(x,y)$ are
  printed as $p_{k_1}(n,a)p_{k_2}(n,a)$ instead of $P_{k_1}(n_1,a)P_{k_2}(n_2,a)$. Both follow
  Mihesan's generating function $(1 - u)^{-n} e^{au} = \sum_{k=0}^\infty \frac{P_k(n,a)}{k!} u^k$
  used throughout Sections 2--4.
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory

/-- The non-negative half-line $[0, \infty) \subseteq \mathbb{R}$. -/
def halfLine : Set ℝ := Set.Ici 0

lemma halfLine_def : halfLine = Set.Ici 0 := by rfl

@[simp]
lemma mem_halfLine {x : ℝ} : x ∈ halfLine ↔ 0 ≤ x := by rfl

/-- The non-negative first quadrant $I = [0, \infty) \times [0, \infty) \subseteq \mathbb{R}^2$. -/
def quadrantI : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0

lemma quadrantI_def : quadrantI = Set.Ici 0 ×ˢ Set.Ici 0 := by rfl

@[simp]
lemma mem_quadrantI {p : ℝ × ℝ} : p ∈ quadrantI ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by rfl

/-- The strictly positive quadrant $\mathbb{R}_+^2 = (0, \infty) \times (0, \infty)$. -/
def posQuadrant : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

lemma posQuadrant_def : posQuadrant = Set.Ioi 0 ×ˢ Set.Ioi 0 := by rfl

@[simp]
lemma mem_posQuadrant {p : ℝ × ℝ} : p ∈ posQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := by rfl

lemma posQuadrant_subset_quadrantI : posQuadrant ⊆ quadrantI := by
  intro p hp
  exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩

lemma zero_mem_quadrantI : (0 : ℝ × ℝ) ∈ quadrantI := ⟨le_rfl, le_rfl⟩

lemma quadrantI_nonempty : quadrantI.Nonempty := ⟨0, zero_mem_quadrantI⟩

/-- The rising factorial (Pochhammer symbol) $(n)_i = n(n+1)\cdots(n+i-1)$ with $(n)_0 = 1$. -/
def pochhammerNat (n i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, ((n : ℝ) + (j : ℝ))

lemma pochhammerNat_def (n i : ℕ) :
    pochhammerNat n i = ∏ j ∈ Finset.range i, ((n : ℝ) + (j : ℝ)) := by rfl

@[simp]
lemma pochhammerNat_zero (n : ℕ) : pochhammerNat n 0 = 1 := by
  simp [pochhammerNat]

lemma pochhammerNat_succ (n i : ℕ) :
    pochhammerNat n (i + 1) = pochhammerNat n i * ((n : ℝ) + (i : ℝ)) := by
  simp [pochhammerNat, Finset.prod_range_succ]

@[simp]
lemma pochhammerNat_one (n : ℕ) : pochhammerNat n 1 = (n : ℝ) := by
  rw [pochhammerNat_succ, pochhammerNat_zero]
  ring

lemma pochhammerNat_two (n : ℕ) : pochhammerNat n 2 = (n : ℝ) * ((n : ℝ) + 1) := by
  rw [pochhammerNat_succ, pochhammerNat_one]
  ring

lemma pochhammerNat_three (n : ℕ) :
    pochhammerNat n 3 = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
  rw [pochhammerNat_succ, pochhammerNat_two]
  ring

lemma pochhammerNat_nonneg (n i : ℕ) : 0 ≤ pochhammerNat n i := by
  unfold pochhammerNat
  apply Finset.prod_nonneg
  intro j _
  positivity

/-- The generalized Baskakov polynomial $P_k(n,a) = \sum_{i=0}^k \binom{k}{i} (n)_i a^{k-i}$. -/
def baskakovPoly (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * pochhammerNat n i * a ^ (k - i)

lemma baskakovPoly_def (n : ℕ) (a : ℝ) (k : ℕ) :
    baskakovPoly n a k =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * pochhammerNat n i * a ^ (k - i) := by
  rfl

@[simp]
lemma baskakovPoly_zero (n : ℕ) (a : ℝ) : baskakovPoly n a 0 = 1 := by
  simp [baskakovPoly]

lemma baskakovPoly_one (n : ℕ) (a : ℝ) : baskakovPoly n a 1 = a + (n : ℝ) := by
  simp [baskakovPoly, Finset.sum_range_succ]

lemma baskakovPoly_two (n : ℕ) (a : ℝ) :
    baskakovPoly n a 2 = a ^ 2 + 2 * (n : ℝ) * a + (n : ℝ) * ((n : ℝ) + 1) := by
  simp [baskakovPoly, Finset.sum_range_succ, pochhammerNat_two]

lemma baskakovPoly_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ baskakovPoly n a k := by
  unfold baskakovPoly
  apply Finset.sum_nonneg
  intro i _
  have h1 : 0 ≤ (Nat.choose k i : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ pochhammerNat n i := pochhammerNat_nonneg n i
  have h3 : 0 ≤ a ^ (k - i) := pow_nonneg ha _
  positivity

/-- The univariate generalized Baskakov basis weight
$W_{n,k}^a(x) = e^{-ax/(1+x)} \frac{P_k(n,a)}{k!} \frac{x^k}{(1+x)^{n+k}}$. -/
noncomputable def baskakovWeight1D (a : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-a * x / (1 + x)) * (baskakovPoly n a k / (Nat.factorial k : ℝ)) *
    (x ^ k / (1 + x) ^ (n + k))

lemma baskakovWeight1D_def (a : ℝ) (n k : ℕ) (x : ℝ) :
    baskakovWeight1D a n k x =
      Real.exp (-a * x / (1 + x)) * (baskakovPoly n a k / (Nat.factorial k : ℝ)) *
        (x ^ k / (1 + x) ^ (n + k)) := by rfl

lemma baskakovWeight1D_nonneg {a : ℝ} (ha : 0 ≤ a) (n k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ baskakovWeight1D a n k x := by
  unfold baskakovWeight1D
  have h1 : 0 ≤ Real.exp (-a * x / (1 + x)) := le_of_lt (Real.exp_pos _)
  have h2 : 0 ≤ baskakovPoly n a k := baskakovPoly_nonneg n ha k
  have h3 : 0 ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ x ^ k := pow_nonneg hx k
  have h5 : 0 ≤ (1 + x) ^ (n + k) := pow_nonneg (by linarith) (n + k)
  positivity

/-- The bivariate generalized Baskakov basis weight
$W_{n_1,n_2,k_1,k_2}^a(x,y) = W_{n_1,k_1}^a(x) W_{n_2,k_2}^a(y)$. -/
noncomputable def baskakovWeight2D (a : ℝ) (n₁ n₂ k₁ k₂ : ℕ) (x y : ℝ) : ℝ :=
  baskakovWeight1D a n₁ k₁ x * baskakovWeight1D a n₂ k₂ y

lemma baskakovWeight2D_def (a : ℝ) (n₁ n₂ k₁ k₂ : ℕ) (x y : ℝ) :
    baskakovWeight2D a n₁ n₂ k₁ k₂ x y =
      baskakovWeight1D a n₁ k₁ x * baskakovWeight1D a n₂ k₂ y := by rfl

lemma baskakovWeight2D_nonneg {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ k₁ k₂ : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ baskakovWeight2D a n₁ n₂ k₁ k₂ x y :=
  mul_nonneg (baskakovWeight1D_nonneg ha n₁ k₁ hx) (baskakovWeight1D_nonneg ha n₂ k₂ hy)

/-- The $k$-th cell average $(n+1) \int_{k/(n+1)}^{(k+1)/(n+1)} f(t)\,dt$ of a univariate
function $f$. -/
noncomputable def kantorovichCellAvg1D (n k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ((n : ℝ) + 1) * ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), f t

lemma kantorovichCellAvg1D_def (n k : ℕ) (f : ℝ → ℝ) :
    kantorovichCellAvg1D n k f =
      ((n : ℝ) + 1) * ∫ t in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1), f t := by
  rfl

/-- The $(k_1, k_2)$-th cell average
$(n_1+1)(n_2+1) \int_{k_2/(n_2+1)}^{(k_2+1)/(n_2+1)}
\int_{k_1/(n_1+1)}^{(k_1+1)/(n_1+1)} f(u,v)\,du\,dv$
of a bivariate function $f$. -/
noncomputable def kantorovichCellAvg2D (n₁ n₂ k₁ k₂ : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) *
    ∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1),
      ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v)

lemma kantorovichCellAvg2D_def (n₁ n₂ k₁ k₂ : ℕ) (f : ℝ × ℝ → ℝ) :
    kantorovichCellAvg2D n₁ n₂ k₁ k₂ f =
      ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) *
        ∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1),
          ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v) := by
  rfl

/-- The univariate generalized Baskakov-Kantorovich operator (equation (1.1)):
$K_n^a(f; x) = (n+1) \sum_{k=0}^\infty W_{n,k}^a(x) \int_{k/(n+1)}^{(k+1)/(n+1)} f(t)\,dt$. -/
noncomputable def baskakovKantorovich1D (a : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, baskakovWeight1D a n k x * kantorovichCellAvg1D n k f

lemma baskakovKantorovich1D_def (a : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    baskakovKantorovich1D a n f x =
      ∑' k : ℕ, baskakovWeight1D a n k x * kantorovichCellAvg1D n k f := by rfl

/-- The bivariate generalized Baskakov-Kantorovich operator (equation (2.1)):
$K_{n_1,n_2}^a(f; x, y) = (n_1+1)(n_2+1) \sum_{k_1=0}^\infty \sum_{k_2=0}^\infty
W_{n_1,n_2,k_1,k_2}^a(x,y) \int_{k_2/(n_2+1)}^{(k_2+1)/(n_2+1)}
\int_{k_1/(n_1+1)}^{(k_1+1)/(n_1+1)} f(u,v)\,du\,dv$. -/
noncomputable def baskakovKantorovich2D (a : ℝ) (n₁ n₂ : ℕ) (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑' k₁ : ℕ, ∑' k₂ : ℕ,
    baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f

lemma baskakovKantorovich2D_def (a : ℝ) (n₁ n₂ : ℕ) (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    baskakovKantorovich2D a n₁ n₂ f x y =
      ∑' k₁ : ℕ, ∑' k₂ : ℕ,
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f := by rfl

/-- Univariate polynomial weight $\omega_\gamma(x) = (1 + x^\gamma)^{-1}$ for
$\gamma \in \mathbb{N}$. -/
noncomputable def weight1D (γ : ℕ) (x : ℝ) : ℝ :=
  (1 + x ^ γ)⁻¹

lemma weight1D_def (γ : ℕ) (x : ℝ) : weight1D γ x = (1 + x ^ γ)⁻¹ := by rfl

lemma weight1D_pos (γ : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < weight1D γ x := by
  unfold weight1D
  have : 0 ≤ x ^ γ := pow_nonneg hx γ
  positivity

lemma weight1D_nonneg (γ : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight1D γ x :=
  le_of_lt (weight1D_pos γ hx)

lemma weight1D_le_one (γ : ℕ) {x : ℝ} (hx : 0 ≤ x) : weight1D γ x ≤ 1 := by
  unfold weight1D
  have h1 : (1 : ℝ) ≤ 1 + x ^ γ := by
    have : 0 ≤ x ^ γ := pow_nonneg hx γ
    linarith
  exact inv_le_one_of_one_le₀ h1

@[simp]
lemma inv_weight1D (γ : ℕ) (x : ℝ) : (weight1D γ x)⁻¹ = 1 + x ^ γ := by
  simp [weight1D]

/-- Bivariate polynomial weight
$\omega_{\gamma_1,\gamma_2}(x,y) = \omega_{\gamma_1}(x)\omega_{\gamma_2}(y)$. -/
noncomputable def weight2D (γ₁ γ₂ : ℕ) (x y : ℝ) : ℝ :=
  weight1D γ₁ x * weight1D γ₂ y

lemma weight2D_def (γ₁ γ₂ : ℕ) (x y : ℝ) :
    weight2D γ₁ γ₂ x y = weight1D γ₁ x * weight1D γ₂ y := by rfl

lemma weight2D_pos (γ₁ γ₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < weight2D γ₁ γ₂ x y :=
  mul_pos (weight1D_pos γ₁ hx) (weight1D_pos γ₂ hy)

lemma weight2D_nonneg (γ₁ γ₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ weight2D γ₁ γ₂ x y :=
  le_of_lt (weight2D_pos γ₁ γ₂ hx hy)

@[simp]
lemma inv_weight2D (γ₁ γ₂ : ℕ) (x y : ℝ) :
    (weight2D γ₁ γ₂ x y)⁻¹ = (1 + x ^ γ₁) * (1 + y ^ γ₂) := by
  simp [weight2D, weight1D, mul_comm]

/-- The polynomial weighted space $C_{\gamma_1,\gamma_2}(I)$ of functions $f$ continuous on $I$
such that $\omega_{\gamma_1,\gamma_2}(x,y) f(x,y)$ is bounded and uniformly continuous on $I$. -/
structure IsWeightedContinuous (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) : Prop where
  /-- Continuity of $f$ on $I = [0,\infty)^2$. -/
  continuousOn : ContinuousOn f quadrantI
  /-- Boundedness of $(x,y) \mapsto \omega_{\gamma_1,\gamma_2}(x,y) f(x,y)$ on $I$. -/
  bounded : Bornology.IsBounded ((fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI)
  /-- Uniform continuity of $(x,y) \mapsto \omega_{\gamma_1,\gamma_2}(x,y) f(x,y)$ on $I$. -/
  uniformContinuousOn :
    UniformContinuousOn (fun p : ℝ × ℝ ↦ weight2D γ₁ γ₂ p.1 p.2 * f p) quadrantI

/-- The weighted supremum norm
$\|f\|_{\gamma_1,\gamma_2} = \sup_{(x,y)\in I} |f(x,y)|\omega_{\gamma_1,\gamma_2}(x,y)$
(equation (2.3)). -/
noncomputable def weightedNorm (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI)

lemma weightedNorm_def (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) :
    weightedNorm γ₁ γ₂ f =
      sSup ((fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI) := by rfl

lemma weightedNorm_nonneg (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) : 0 ≤ weightedNorm γ₁ γ₂ f := by
  unfold weightedNorm
  by_cases hbdd :
      BddAbove ((fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI)
  · apply le_csSup_of_le hbdd (Set.mem_image_of_mem _ zero_mem_quadrantI)
    exact mul_nonneg (abs_nonneg _) (weight2D_nonneg γ₁ γ₂ le_rfl le_rfl)
  · rw [csSup_of_not_bddAbove hbdd, Real.sSup_empty]

lemma mul_weight2D_le_weightedNorm {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hbdd : Bornology.IsBounded ((fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |f (x, y)| * weight2D γ₁ γ₂ x y ≤ weightedNorm γ₁ γ₂ f :=
  le_csSup hbdd.bddAbove (Set.mem_image_of_mem _ ⟨hx, hy⟩)

lemma abs_le_weightedNorm_div_weight2D {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hbdd : Bornology.IsBounded ((fun p : ℝ × ℝ ↦ |f p| * weight2D γ₁ γ₂ p.1 p.2) '' quadrantI))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |f (x, y)| ≤ weightedNorm γ₁ γ₂ f / weight2D γ₁ γ₂ x y := by
  rw [le_div_iff₀ (weight2D_pos γ₁ γ₂ hx hy)]
  exact mul_weight2D_le_weightedNorm hbdd hx hy

/-- The bivariate forward difference $\Delta_{h,\delta} f(x,y) = f(x+h, y+\delta) - f(x,y)$. -/
def finiteDiff2D (f : ℝ × ℝ → ℝ) (h δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  f (p.1 + h, p.2 + δ) - f p

lemma finiteDiff2D_def (f : ℝ × ℝ → ℝ) (h δ : ℝ) (p : ℝ × ℝ) :
    finiteDiff2D f h δ p = f (p.1 + h, p.2 + δ) - f p := by rfl

@[simp]
lemma finiteDiff2D_apply (f : ℝ × ℝ → ℝ) (h δ x y : ℝ) :
    finiteDiff2D f h δ (x, y) = f (x + h, y + δ) - f (x, y) := by rfl

/-- The weighted modulus of continuity
$\omega(f, C_{\gamma_1,\gamma_2}; t, s) =
\sup_{0 < h < t, 0 < \delta < s} \|\Delta_{h,\delta} f\|_{\gamma_1,\gamma_2}$
(equation (2.4)). -/
noncomputable def weightedModulus (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) (t s : ℝ) : ℝ :=
  sSup ((fun q : ℝ × ℝ ↦ weightedNorm γ₁ γ₂ (finiteDiff2D f q.1 q.2)) ''
    (Set.Ioo 0 t ×ˢ Set.Ioo 0 s))

lemma weightedModulus_def (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) (t s : ℝ) :
    weightedModulus γ₁ γ₂ f t s =
      sSup ((fun q : ℝ × ℝ ↦ weightedNorm γ₁ γ₂ (finiteDiff2D f q.1 q.2)) ''
        (Set.Ioo 0 t ×ˢ Set.Ioo 0 s)) := by rfl

/-- First partial derivative $\frac{\partial f}{\partial x}(x,y)$ on $I = [0,\infty)^2$. -/
noncomputable def partialDerivX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun u ↦ f (u, p.2)) (Set.Ici 0) p.1

lemma partialDerivX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivX f p = derivWithin (fun u ↦ f (u, p.2)) (Set.Ici 0) p.1 := by rfl

/-- First partial derivative $\frac{\partial f}{\partial y}(x,y)$ on $I = [0,\infty)^2$. -/
noncomputable def partialDerivY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun v ↦ f (p.1, v)) (Set.Ici 0) p.2

lemma partialDerivY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivY f p = derivWithin (fun v ↦ f (p.1, v)) (Set.Ici 0) p.2 := by rfl

/-- Second partial derivative $\frac{\partial^2 f}{\partial x^2}(x,y)$ on $I$. -/
noncomputable def partialDerivXX (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialDerivX (partialDerivX f)

lemma partialDerivXX_def (f : ℝ × ℝ → ℝ) :
    partialDerivXX f = partialDerivX (partialDerivX f) := by rfl

/-- Mixed second partial derivative $\frac{\partial^2 f}{\partial x \partial y}(x,y)$ on $I$. -/
noncomputable def partialDerivXY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialDerivY (partialDerivX f)

lemma partialDerivXY_def (f : ℝ × ℝ → ℝ) :
    partialDerivXY f = partialDerivY (partialDerivX f) := by rfl

/-- Second partial derivative $\frac{\partial^2 f}{\partial y^2}(x,y)$ on $I$. -/
noncomputable def partialDerivYY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialDerivY (partialDerivY f)

lemma partialDerivYY_def (f : ℝ × ℝ → ℝ) :
    partialDerivYY f = partialDerivY (partialDerivY f) := by rfl

/-- Third partial derivative $\frac{\partial^3 f}{\partial x^3}(x,y)$ on $I$. -/
noncomputable def partialDerivXXX (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialDerivX (partialDerivXX f)

lemma partialDerivXXX_def (f : ℝ × ℝ → ℝ) :
    partialDerivXXX f = partialDerivX (partialDerivXX f) := by rfl

/-- Mixed third partial derivative $\frac{\partial^3 f}{\partial x^2 \partial y}(x,y)$ on $I$. -/
noncomputable def partialDerivXXY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialDerivY (partialDerivXX f)

lemma partialDerivXXY_def (f : ℝ × ℝ → ℝ) :
    partialDerivXXY f = partialDerivY (partialDerivXX f) := by rfl

/-- Mixed third partial derivative $\frac{\partial^3 f}{\partial x \partial y^2}(x,y)$ on $I$. -/
noncomputable def partialDerivXYY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialDerivY (partialDerivXY f)

lemma partialDerivXYY_def (f : ℝ × ℝ → ℝ) :
    partialDerivXYY f = partialDerivY (partialDerivXY f) := by rfl

/-- Third partial derivative $\frac{\partial^3 f}{\partial y^3}(x,y)$ on $I$. -/
noncomputable def partialDerivYYY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialDerivY (partialDerivYY f)

lemma partialDerivYYY_def (f : ℝ × ℝ → ℝ) :
    partialDerivYYY f = partialDerivY (partialDerivYY f) := by rfl

/-- The first-order weighted smooth space $C_{\gamma_1,\gamma_2}^1(I)$ of functions
$f \in C_{\gamma_1,\gamma_2}(I)$ whose partial derivatives $f_x, f_y$ exist on $I$ and belong to
$C_{\gamma_1,\gamma_2}(I)$. -/
structure IsWeightedC1 (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) : Prop extends
    IsWeightedContinuous γ₁ γ₂ f where
  /-- Differentiability with respect to $x$ on $[0,\infty)$. -/
  diffX : ∀ p ∈ quadrantI, DifferentiableWithinAt ℝ (fun u ↦ f (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability with respect to $y$ on $[0,\infty)$. -/
  diffY : ∀ p ∈ quadrantI, DifferentiableWithinAt ℝ (fun v ↦ f (p.1, v)) (Set.Ici 0) p.2
  /-- Membership $f_x \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_x : IsWeightedContinuous γ₁ γ₂ (partialDerivX f)
  /-- Membership $f_y \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_y : IsWeightedContinuous γ₁ γ₂ (partialDerivY f)

/-- The second-order weighted smooth space $C_{\gamma_1,\gamma_2}^2(I)$ of functions
$f \in C_{\gamma_1,\gamma_2}^1(I)$ whose second-order partial derivatives $f_{xx}, f_{xy}, f_{yy}$
exist on $I$, satisfy Schwarz symmetry, and belong to $C_{\gamma_1,\gamma_2}(I)$. -/
structure IsWeightedC2 (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) : Prop extends
    IsWeightedC1 γ₁ γ₂ f where
  /-- Differentiability of $f_x$ with respect to $x$ on $[0,\infty)$. -/
  diffXX : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun u ↦ partialDerivX f (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability of $f_x$ with respect to $y$ on $[0,\infty)$. -/
  diffXY : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun v ↦ partialDerivX f (p.1, v)) (Set.Ici 0) p.2
  /-- Differentiability of $f_y$ with respect to $x$ on $[0,\infty)$. -/
  diffYX : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun u ↦ partialDerivY f (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability of $f_y$ with respect to $y$ on $[0,\infty)$. -/
  diffYY : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun v ↦ partialDerivY f (p.1, v)) (Set.Ici 0) p.2
  /-- Symmetry of mixed second partial derivatives on $I$. -/
  symm_xy : ∀ p ∈ quadrantI, partialDerivX (partialDerivY f) p = partialDerivXY f p
  /-- Membership $f_{xx} \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_xx : IsWeightedContinuous γ₁ γ₂ (partialDerivXX f)
  /-- Membership $f_{xy} \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_xy : IsWeightedContinuous γ₁ γ₂ (partialDerivXY f)
  /-- Membership $f_{yy} \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_yy : IsWeightedContinuous γ₁ γ₂ (partialDerivYY f)

/-- The third-order weighted smooth space $C_{\gamma_1,\gamma_2}^3(I)$ of functions
$f \in C_{\gamma_1,\gamma_2}^2(I)$ whose third-order partial derivatives
$f_{xxx}, f_{xxy}, f_{xyy}, f_{yyy}$ exist on $I$, satisfy Schwarz symmetry, and belong to
$C_{\gamma_1,\gamma_2}(I)$. -/
structure IsWeightedC3 (γ₁ γ₂ : ℕ) (f : ℝ × ℝ → ℝ) : Prop extends
    IsWeightedC2 γ₁ γ₂ f where
  /-- Differentiability of $f_{xx}$ with respect to $x$ on $[0,\infty)$. -/
  diffXXX : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun u ↦ partialDerivXX f (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability of $f_{xx}$ with respect to $y$ on $[0,\infty)$. -/
  diffXXY : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun v ↦ partialDerivXX f (p.1, v)) (Set.Ici 0) p.2
  /-- Differentiability of $f_{xy}$ with respect to $x$ on $[0,\infty)$. -/
  diffXYX : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun u ↦ partialDerivXY f (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability of $f_{xy}$ with respect to $y$ on $[0,\infty)$. -/
  diffXYY : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun v ↦ partialDerivXY f (p.1, v)) (Set.Ici 0) p.2
  /-- Differentiability of $f_{yy}$ with respect to $x$ on $[0,\infty)$. -/
  diffYYX : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun u ↦ partialDerivYY f (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability of $f_{yy}$ with respect to $y$ on $[0,\infty)$. -/
  diffYYY : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun v ↦ partialDerivYY f (p.1, v)) (Set.Ici 0) p.2
  /-- Symmetry of mixed third partial derivatives $(f_{xy})_x = f_{xxy}$ on $I$. -/
  symm_xxy : ∀ p ∈ quadrantI, partialDerivX (partialDerivXY f) p = partialDerivXXY f p
  /-- Symmetry of mixed third partial derivatives $(f_{yy})_x = f_{xyy}$ on $I$. -/
  symm_xyy : ∀ p ∈ quadrantI, partialDerivX (partialDerivYY f) p = partialDerivXYY f p
  /-- Membership $f_{xxx} \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_xxx : IsWeightedContinuous γ₁ γ₂ (partialDerivXXX f)
  /-- Membership $f_{xxy} \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_xxy : IsWeightedContinuous γ₁ γ₂ (partialDerivXXY f)
  /-- Membership $f_{xyy} \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_xyy : IsWeightedContinuous γ₁ γ₂ (partialDerivXYY f)
  /-- Membership $f_{yyy} \in C_{\gamma_1,\gamma_2}(I)$. -/
  weighted_yyy : IsWeightedContinuous γ₁ γ₂ (partialDerivYYY f)

/-- The $r$-th order central moment of $K_n^a$ (Lemma 1):
$u_{n,r}^a(x) := K_n^a((t - x)^r; x)$. -/
noncomputable def centralMoment1D (a : ℝ) (n r : ℕ) (x : ℝ) : ℝ :=
  baskakovKantorovich1D a n (fun t ↦ (t - x) ^ r) x

lemma centralMoment1D_def (a : ℝ) (n r : ℕ) (x : ℝ) :
    centralMoment1D a n r x = baskakovKantorovich1D a n (fun t ↦ (t - x) ^ r) x := by rfl

/-- The two-dimensional test monomial $e_{i,j}(x,y) = x^i y^j$ (Lemma 2). -/
def testMonomial (i j : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ i * p.2 ^ j

lemma testMonomial_def (i j : ℕ) (p : ℝ × ℝ) :
    testMonomial i j p = p.1 ^ i * p.2 ^ j := by rfl

@[simp]
lemma testMonomial_apply (i j : ℕ) (x y : ℝ) :
    testMonomial i j (x, y) = x ^ i * y ^ j := by rfl

/-- The Baskakov step-weight function $\phi(x) = \sqrt{x(1+x)}$ (Remark 1). -/
noncomputable def phiBaskakov (x : ℝ) : ℝ :=
  Real.sqrt (x * (1 + x))

lemma phiBaskakov_def (x : ℝ) : phiBaskakov x = Real.sqrt (x * (1 + x)) := by rfl

lemma phiBaskakov_sq {x : ℝ} (hx : 0 ≤ x) : (phiBaskakov x) ^ 2 = x * (1 + x) := by
  unfold phiBaskakov
  exact Real.sq_sqrt (by positivity)

/-- The squared local rate scale
$\{\delta_n^a(x)\}^2 = \phi^2(x) + \frac{(1+a)^2}{n+1} = x(1+x) + \frac{(1+a)^2}{n+1}$
(Remark 1). -/
noncomputable def deltaSqBaskakov (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (phiBaskakov x) ^ 2 + (1 + a) ^ 2 / ((n : ℝ) + 1)

lemma deltaSqBaskakov_def (a : ℝ) (n : ℕ) (x : ℝ) :
    deltaSqBaskakov a n x = (phiBaskakov x) ^ 2 + (1 + a) ^ 2 / ((n : ℝ) + 1) := by rfl

lemma deltaSqBaskakov_eq {a : ℝ} (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    deltaSqBaskakov a n x = x * (1 + x) + (1 + a) ^ 2 / ((n : ℝ) + 1) := by
  rw [deltaSqBaskakov, phiBaskakov_sq hx]

lemma deltaSqBaskakov_pos {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (x : ℝ) :
    0 < deltaSqBaskakov a n x := by
  unfold deltaSqBaskakov
  have h1 : 0 ≤ (phiBaskakov x) ^ 2 := sq_nonneg _
  have h2 : 0 < (1 + a) ^ 2 / ((n : ℝ) + 1) := by
    apply div_pos
    · exact sq_pos_of_pos (by linarith)
    · positivity
  linarith

lemma deltaSqBaskakov_nonneg (a : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ deltaSqBaskakov a n x := by
  unfold deltaSqBaskakov
  positivity

/-- The local rate scale $\delta_n^a(x) = \sqrt{\phi^2(x) + \frac{(1+a)^2}{n+1}}$
(Remark 1). -/
noncomputable def deltaBaskakov (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (deltaSqBaskakov a n x)

lemma deltaBaskakov_def (a : ℝ) (n : ℕ) (x : ℝ) :
    deltaBaskakov a n x = Real.sqrt (deltaSqBaskakov a n x) := by rfl

@[simp]
lemma deltaBaskakov_sq (a : ℝ) (n : ℕ) (x : ℝ) :
    (deltaBaskakov a n x) ^ 2 = deltaSqBaskakov a n x :=
  Real.sq_sqrt (deltaSqBaskakov_nonneg a n x)

lemma deltaBaskakov_pos {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (x : ℝ) :
    0 < deltaBaskakov a n x :=
  Real.sqrt_pos.mpr (deltaSqBaskakov_pos ha n x)

lemma deltaBaskakov_nonneg (a : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ deltaBaskakov a n x :=
  Real.sqrt_nonneg _

/-- The space $C_B(I)$ of bounded and uniformly continuous functions on $I = [0,\infty)^2$
(Section 4.1, line 239). -/
structure IsBoundedUniformContinuous (f : ℝ × ℝ → ℝ) : Prop where
  /-- Boundedness of $f$ on $I$. -/
  bounded : Bornology.IsBounded ((fun p : ℝ × ℝ ↦ |f p|) '' quadrantI)
  /-- Uniform continuity of $f$ on $I$. -/
  uniformContinuousOn : UniformContinuousOn f quadrantI

lemma IsBoundedUniformContinuous.continuousOn {f : ℝ × ℝ → ℝ}
    (hf : IsBoundedUniformContinuous f) : ContinuousOn f quadrantI :=
  hf.uniformContinuousOn.continuousOn

/-- The supremum norm $\|f\|_{C_B(I)} = \sup_{(x,y)\in I} |f(x,y)|$ on $C_B(I)$. -/
noncomputable def supNormI (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p|) '' quadrantI)

lemma supNormI_def (f : ℝ × ℝ → ℝ) :
    supNormI f = sSup ((fun p : ℝ × ℝ ↦ |f p|) '' quadrantI) := by rfl

lemma supNormI_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ supNormI f := by
  unfold supNormI
  by_cases hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |f p|) '' quadrantI)
  · exact le_csSup_of_le hbdd (Set.mem_image_of_mem _ zero_mem_quadrantI) (abs_nonneg _)
  · rw [csSup_of_not_bddAbove hbdd, Real.sSup_empty]

lemma abs_le_supNormI {f : ℝ × ℝ → ℝ}
    (hbdd : Bornology.IsBounded ((fun p : ℝ × ℝ ↦ |f p|) '' quadrantI))
    {p : ℝ × ℝ} (hp : p ∈ quadrantI) :
    |f p| ≤ supNormI f :=
  le_csSup hbdd.bddAbove (Set.mem_image_of_mem _ hp)

/-- The space $C_B^2(I)$ of functions $g \in C_B(I)$ whose first and second unmixed partial
derivatives with respect to $x$ and $y$ exist on $I$ and belong to $C_B(I)$
(Section 4.1, lines 240--244). -/
structure IsCB2 (g : ℝ × ℝ → ℝ) : Prop extends IsBoundedUniformContinuous g where
  /-- Differentiability with respect to $x$ on $[0,\infty)$. -/
  diffX : ∀ p ∈ quadrantI, DifferentiableWithinAt ℝ (fun u ↦ g (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability of $g_x$ with respect to $x$ on $[0,\infty)$. -/
  diffXX : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun u ↦ partialDerivX g (u, p.2)) (Set.Ici 0) p.1
  /-- Differentiability with respect to $y$ on $[0,\infty)$. -/
  diffY : ∀ p ∈ quadrantI, DifferentiableWithinAt ℝ (fun v ↦ g (p.1, v)) (Set.Ici 0) p.2
  /-- Differentiability of $g_y$ with respect to $y$ on $[0,\infty)$. -/
  diffYY : ∀ p ∈ quadrantI,
    DifferentiableWithinAt ℝ (fun v ↦ partialDerivY g (p.1, v)) (Set.Ici 0) p.2
  /-- Membership $g_x \in C_B(I)$. -/
  cb_x : IsBoundedUniformContinuous (partialDerivX g)
  /-- Membership $g_{xx} \in C_B(I)$. -/
  cb_xx : IsBoundedUniformContinuous (partialDerivXX g)
  /-- Membership $g_y \in C_B(I)$. -/
  cb_y : IsBoundedUniformContinuous (partialDerivY g)
  /-- Membership $g_{yy} \in C_B(I)$. -/
  cb_yy : IsBoundedUniformContinuous (partialDerivYY g)

/-- The $C_B^2(I)$ norm
$\|g\|_{C_B^2(I)} = \|g\|_{C_B(I)} + \sum_{i=1}^2 \|\frac{\partial^i g}{\partial x^i}\|_{C_B(I)}
+ \sum_{i=1}^2 \|\frac{\partial^i g}{\partial y^i}\|_{C_B(I)}$ (Section 4.1, line 243). -/
noncomputable def normCB2 (g : ℝ × ℝ → ℝ) : ℝ :=
  supNormI g + (supNormI (partialDerivX g) + supNormI (partialDerivXX g)) +
    (supNormI (partialDerivY g) + supNormI (partialDerivYY g))

lemma normCB2_def (g : ℝ × ℝ → ℝ) :
    normCB2 g =
      supNormI g + (supNormI (partialDerivX g) + supNormI (partialDerivXX g)) +
        (supNormI (partialDerivY g) + supNormI (partialDerivYY g)) := by rfl

lemma normCB2_nonneg (g : ℝ × ℝ → ℝ) : 0 ≤ normCB2 g := by
  unfold normCB2
  have h0 := supNormI_nonneg g
  have h1 := supNormI_nonneg (partialDerivX g)
  have h2 := supNormI_nonneg (partialDerivXX g)
  have h3 := supNormI_nonneg (partialDerivY g)
  have h4 := supNormI_nonneg (partialDerivYY g)
  linarith

/-- Peetre's $K$-functional
$\mathcal{K}(f; \delta) = \inf_{g \in C_B^2(I)} \{\|f - g\|_{C_B(I)} + \delta \|g\|_{C_B^2(I)}\}$
(Section 4.1, line 246). -/
noncomputable def peetreKFunctional (f : ℝ × ℝ → ℝ) (δ : ℝ) : ℝ :=
  sInf ((fun g : ℝ × ℝ → ℝ ↦ supNormI (fun p ↦ f p - g p) + δ * normCB2 g) '' {g | IsCB2 g})

lemma peetreKFunctional_def (f : ℝ × ℝ → ℝ) (δ : ℝ) :
    peetreKFunctional f δ =
      sInf ((fun g : ℝ × ℝ → ℝ ↦ supNormI (fun p ↦ f p - g p) + δ * normCB2 g) ''
        {g | IsCB2 g}) := by rfl

/-- The second-order modulus of continuity $\omega_2(f; r)$ on $I = [0,\infty)^2$
(Section 4.1, lines 252--254):
$\omega_2(f; r) = \sup_{0 < \|h\|_\infty \le r} \sup_{p \in I} |f(p + 2h) - 2f(p + h) + f(p)|$. -/
noncomputable def secondModulus2D (f : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup ({0} ∪
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      |f (q.1.1 + 2 * q.2.1, q.1.2 + 2 * q.2.2) -
        2 * f (q.1.1 + q.2.1, q.1.2 + q.2.2) + f q.1|) ''
      (quadrantI ×ˢ (Set.Icc 0 r ×ˢ Set.Icc 0 r)))

lemma secondModulus2D_def (f : ℝ × ℝ → ℝ) (r : ℝ) :
    secondModulus2D f r =
      sSup ({0} ∪
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
          |f (q.1.1 + 2 * q.2.1, q.1.2 + 2 * q.2.2) -
            2 * f (q.1.1 + q.2.1, q.1.2 + q.2.2) + f q.1|) ''
          (quadrantI ×ˢ (Set.Icc 0 r ×ˢ Set.Icc 0 r))) := by rfl

/-- The complete modulus of continuity for the bivariate case (Section 4.1, line 256):
$\omega(f; \delta) = \sup \{|f(u,v) - f(x,y)| : (u,v), (x,y) \in I \text{ and }
\sqrt{(u-x)^2 + (v-y)^2} \le \delta\}$. -/
noncomputable def completeModulus2D (f : ℝ × ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |f q.1 - f q.2|) ''
    {q : (ℝ × ℝ) × (ℝ × ℝ) |
      q.1 ∈ quadrantI ∧ q.2 ∈ quadrantI ∧
        Real.sqrt ((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2) ≤ δ})

lemma completeModulus2D_def (f : ℝ × ℝ → ℝ) (δ : ℝ) :
    completeModulus2D f δ =
      sSup ((fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ |f q.1 - f q.2|) ''
        {q : (ℝ × ℝ) × (ℝ × ℝ) |
          q.1 ∈ quadrantI ∧ q.2 ∈ quadrantI ∧
            Real.sqrt ((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2) ≤ δ}) := by rfl

/-- The partial modulus of continuity with respect to $x$ (Section 4.1, line 258):
$\omega_b(f; \delta) = \sup \{|f(x_1, y) - f(x_2, y)| : x_1, x_2, y \ge 0 \text{ and }
|x_1 - x_2| \le \delta\}$. -/
noncomputable def partialModulusX (f : ℝ × ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun q : (ℝ × ℝ) × ℝ ↦ |f (q.1.1, q.2) - f (q.1.2, q.2)|) ''
    {q : (ℝ × ℝ) × ℝ |
      0 ≤ q.1.1 ∧ 0 ≤ q.1.2 ∧ 0 ≤ q.2 ∧ |q.1.1 - q.1.2| ≤ δ})

lemma partialModulusX_def (f : ℝ × ℝ → ℝ) (δ : ℝ) :
    partialModulusX f δ =
      sSup ((fun q : (ℝ × ℝ) × ℝ ↦ |f (q.1.1, q.2) - f (q.1.2, q.2)|) ''
        {q : (ℝ × ℝ) × ℝ |
          0 ≤ q.1.1 ∧ 0 ≤ q.1.2 ∧ 0 ≤ q.2 ∧ |q.1.1 - q.1.2| ≤ δ}) := by rfl

/-- The partial modulus of continuity with respect to $y$ (Section 4.1, line 259):
$\omega_c(f; \delta) = \sup \{|f(x, y_1) - f(x, y_2)| : x, y_1, y_2 \ge 0 \text{ and }
|y_1 - y_2| \le \delta\}$. -/
noncomputable def partialModulusY (f : ℝ × ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun q : ℝ × (ℝ × ℝ) ↦ |f (q.1, q.2.1) - f (q.1, q.2.2)|) ''
    {q : ℝ × (ℝ × ℝ) |
      0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ |q.2.1 - q.2.2| ≤ δ})

lemma partialModulusY_def (f : ℝ × ℝ → ℝ) (δ : ℝ) :
    partialModulusY f δ =
      sSup ((fun q : ℝ × (ℝ × ℝ) ↦ |f (q.1, q.2.1) - f (q.1, q.2.2)|) ''
        {q : ℝ × (ℝ × ℝ) |
          0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ |q.2.1 - q.2.2| ≤ δ}) := by rfl

/-- The Peetre scale parameter
$M_{n_1,n_2}(x,y) = \frac{\{\delta_{n_1}^a(x)\}^2}{n_1+1} + \frac{\{\delta_{n_2}^a(y)\}^2}{n_2+1}$
(Theorem 1, line 274). -/
noncomputable def peetreScale (a : ℝ) (n₁ n₂ : ℕ) (x y : ℝ) : ℝ :=
  deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1) + deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1)

lemma peetreScale_def (a : ℝ) (n₁ n₂ : ℕ) (x y : ℝ) :
    peetreScale a n₁ n₂ x y =
      deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1) + deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1) := by rfl

lemma peetreScale_pos {a : ℝ} (ha : 0 ≤ a) (n₁ n₂ : ℕ) (x y : ℝ) :
    0 < peetreScale a n₁ n₂ x y := by
  unfold peetreScale
  have h1 : 0 < deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1) :=
    div_pos (deltaSqBaskakov_pos ha n₁ x) (by positivity)
  have h2 : 0 < deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1) :=
    div_pos (deltaSqBaskakov_pos ha n₂ y) (by positivity)
  linarith

lemma peetreScale_nonneg (a : ℝ) (n₁ n₂ : ℕ) (x y : ℝ) :
    0 ≤ peetreScale a n₁ n₂ x y := by
  unfold peetreScale
  have h1 : 0 ≤ deltaSqBaskakov a n₁ x / ((n₁ : ℝ) + 1) :=
    div_nonneg (deltaSqBaskakov_nonneg a n₁ x) (by positivity)
  have h2 : 0 ≤ deltaSqBaskakov a n₂ y / ((n₂ : ℝ) + 1) :=
    div_nonneg (deltaSqBaskakov_nonneg a n₂ y) (by positivity)
  linarith

/-- The shifted point $\bar{x}_n = \frac{1}{n+1}(nx + \frac{ax}{1+x} + \frac{1}{2})$ used in the
auxiliary operator $\overline{K}_{n_1,n_2}^a$ (equation (4.2)). -/
noncomputable def shiftedPoint1D (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) * x + a * x / (1 + x) + 1 / 2) / ((n : ℝ) + 1)

lemma shiftedPoint1D_def (a : ℝ) (n : ℕ) (x : ℝ) :
    shiftedPoint1D a n x = ((n : ℝ) * x + a * x / (1 + x) + 1 / 2) / ((n : ℝ) + 1) := by rfl

lemma shiftedPoint1D_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ shiftedPoint1D a n x := by
  unfold shiftedPoint1D
  have h1 : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
  have h2 : 0 ≤ a * x / (1 + x) := div_nonneg (mul_nonneg ha hx) (by linarith)
  positivity

lemma shiftedPoint1D_sub (a : ℝ) (n : ℕ) (x : ℝ) :
    shiftedPoint1D a n x - x = (-x + a * x / (1 + x) + 1 / 2) / ((n : ℝ) + 1) := by
  unfold shiftedPoint1D
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The auxiliary operator $\overline{K}_{n_1,n_2}^a(f; x, y)$ (equation (4.2)):
$\overline{K}_{n_1,n_2}^a(f; x, y) = K_{n_1,n_2}^a(f; x, y)
- f(\bar{x}_{n_1}, \bar{y}_{n_2}) + f(x, y)$. -/
noncomputable def auxOperator2D (a : ℝ) (n₁ n₂ : ℕ) (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  baskakovKantorovich2D a n₁ n₂ f x y -
    f (shiftedPoint1D a n₁ x, shiftedPoint1D a n₂ y) + f (x, y)

lemma auxOperator2D_def (a : ℝ) (n₁ n₂ : ℕ) (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    auxOperator2D a n₁ n₂ f x y =
      baskakovKantorovich2D a n₁ n₂ f x y -
        f (shiftedPoint1D a n₁ x, shiftedPoint1D a n₂ y) + f (x, y) := by rfl

/-- The bivariate Steklov averaging function $f_{h,\delta}$ (equation (4.12)):
$f_{h,\delta}(x,y) = \frac{1}{h\delta} \int_0^h \int_0^\delta f(x+u, y+v)\,dv\,du$. -/
noncomputable def steklovAverage2D (f : ℝ × ℝ → ℝ) (h δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (h * δ)⁻¹ * ∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..δ, f (p.1 + u, p.2 + v)

lemma steklovAverage2D_def (f : ℝ × ℝ → ℝ) (h δ : ℝ) (p : ℝ × ℝ) :
    steklovAverage2D f h δ p =
      (h * δ)⁻¹ * ∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..δ, f (p.1 + u, p.2 + v) := by rfl

@[simp]
lemma steklovAverage2D_apply (f : ℝ × ℝ → ℝ) (h δ x y : ℝ) :
    steklovAverage2D f h δ (x, y) =
      (h * δ)⁻¹ * ∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..δ, f (x + u, y + v) := by rfl

/-- For a product function $f(u,v) = f_1(u) f_2(v)$ with continuous factors on $[0,\infty)$,
the cell average factorizes into the product of the 1D cell averages. -/
lemma kantorovichCellAvg2D_mul_split (n₁ n₂ k₁ k₂ : ℕ) (f₁ f₂ : ℝ → ℝ) :
    kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f₁ p.1 * f₂ p.2) =
      kantorovichCellAvg1D n₁ k₁ f₁ * kantorovichCellAvg1D n₂ k₂ f₂ := by
  unfold kantorovichCellAvg2D kantorovichCellAvg1D
  have h1 :
      (∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1),
        ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1),
          f₁ u * f₂ v) =
      (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f₁ u) *
        (∫ v in (k₂ : ℝ) / ((n₂ : ℝ) + 1)..((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1), f₂ v) := by
    simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [h1]
  ring

/-- Tensor product factorization of the bivariate generalized Baskakov-Kantorovich operator
(equation (2.2)): if $f(u,v) = f_1(u) f_2(v)$ for all $(u,v)$, then
$K_{n_1,n_2}^a(f; x, y) = K_{n_1}^a(f_1; x) K_{n_2}^a(f_2; y)$. -/
theorem baskakovKantorovich2D_mul_split (a : ℝ) (n₁ n₂ : ℕ) (f₁ f₂ : ℝ → ℝ) (x y : ℝ) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f₁ p.1 * f₂ p.2) x y =
      baskakovKantorovich1D a n₁ f₁ x * baskakovKantorovich1D a n₂ f₂ y := by
  unfold baskakovKantorovich2D baskakovKantorovich1D baskakovWeight2D
  simp_rw [kantorovichCellAvg2D_mul_split]
  have hinner : ∀ k₁ : ℕ,
      (∑' k₂ : ℕ, (baskakovWeight1D a n₁ k₁ x * baskakovWeight1D a n₂ k₂ y) *
        (kantorovichCellAvg1D n₁ k₁ f₁ * kantorovichCellAvg1D n₂ k₂ f₂)) =
      (baskakovWeight1D a n₁ k₁ x * kantorovichCellAvg1D n₁ k₁ f₁) *
        ∑' k₂ : ℕ, baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg1D n₂ k₂ f₂ := by
    intro k₁
    rw [← tsum_mul_left]
    congr 1
    ext k₂
    ring
  simp_rw [hinner, tsum_mul_right]

end Papers.arxiv_1505_06071

end
