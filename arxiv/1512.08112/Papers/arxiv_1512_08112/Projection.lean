module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Wen Deng, Ji-Qing Han, "Ramanujan
   subspace pursuit for signal periodic decomposition", arXiv:1512.08112 (v1),
   https://arxiv.org/abs/1512.08112. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_1512_08112.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Orthogonal Projection into Ramanujan Subspaces

This module formalizes Section 2.3 and Section 3 of Shi-Wen Deng and Ji-Qing Han, *Ramanujan
subspace pursuit for signal periodic decomposition* (`arXiv:1512.08112v1`).

## Main declarations

* `ramanujanProjMatrix_isSymm`, `ramanujanMatrix_mul_self`,
  `ramanujanProjMatrix_isIdempotentElem`, `toEuclideanLin_ramanujanProjMatrix_eq_starProjection`:
  symmetry, idempotence, and orthogonal projection property of $\mathbf{P}_q = \mathbf{B}_q / q$.
* `trace_ramanujanProjMatrix`, `finrank_ramanujanSubspaceBase`, `rank_ramanujanMatrix`,
  `finrank_ramanujanSubspace_of_le`: trace, rank, and dimension $\phi(q)$ of $\mathbf{B}_q$,
  $\mathbf{P}_q$, and $\mathcal{S}_q$.
* `isExactlyPeriodicSeq_of_mem_ramanujanSubspaceBase`,
  `isExactlyPeriodicSignal_of_mem_ramanujanSubspace`: every nonzero vector in $\mathcal{S}_q$ is
  an exactly $q$-periodic sequence (and an exactly $q$-periodic finite signal when
  $N \ge 2q - 1$).
* `ramanujanStackedMatrix`, `ramanujanMulProjMatrix`, `signalBlock`, `blockMean`,
  `starProjection_ramanujanSubspace_mul_eq_periodicExtend_blockMean`: multiple-period stacked
  matrix $\mathbf{C}_{qM}$, block projection matrix $\widetilde{\mathbf{P}}_q$, and block-mean
  orthogonal projection formula when $N = qM$.
* `zeroPadSignal`, `weightedBlockMean`, `weightedBlockMeanProj`,
  `weightedBlockMeanProj_eq_starProjection_of_dvd`, `weightedBlockMeanProj_idem`: zero-padded
  weighted block-mean projection operator for arbitrary length $N \ge q$.
* `weightedBlockMeanProj_not_orthogonal_counterexample`: concrete witness ($N = 4$, $q = 3$)
  showing that the zero-padded weighted block-mean projection is oblique (non-orthogonal) when
  $q \nmid N$.

## Source correspondence (`arXiv:1512.08112v1`, `script_RSP.tex`)

* Section 2.3, Equation (8) (`script_RSP.tex:736-767`): `ramanujanProjMatrix_isSymm`,
  `ramanujanMatrix_mul_self`, `ramanujanProjMatrix_isIdempotentElem`,
  `toEuclideanLin_ramanujanProjMatrix_eq_starProjection`, `trace_ramanujanProjMatrix`,
  `rank_ramanujanMatrix`, `finrank_ramanujanSubspaceBase`,
  `isExactlyPeriodicSeq_of_mem_ramanujanSubspaceBase`,
  `isExactlyPeriodicSignal_of_mem_ramanujanSubspace`.
* Section 3.1, Equations (11)–(13) (`script_RSP.tex:790-825`):
  `ramanujanStackedMatrix`, `ramanujanMulProjMatrix`,
  `transpose_ramanujanStackedMatrix_mul_self`, `ramanujanMulProjMatrix_eq_stacked_mul_transpose`,
  `range_toEuclideanLin_ramanujanMulProjMatrix_eq`, `finrank_ramanujanSubspace_mul`,
  `toEuclideanLin_ramanujanMulProjMatrix_eq_starProjection`.
* Theorem 1, Equations (14), (16) (`script_RSP.tex:836-865`): `signalBlock`, `blockMean`,
  `starProjection_ramanujanSubspace_mul_eq_periodicExtend_blockMean`.
* Section 3.2 zero-padded block-mean construction (`script_RSP.tex:910-926`): `zeroPadSignal`,
  `weightedBlockMean`, `weightedBlockMeanProj`,
  `weightedBlockMeanProj_eq_starProjection_of_dvd`, `weightedBlockMeanProj_idem`.

## Formalization notes

* In Section 3.1, Equation (11) (`script_RSP.tex:808-819`),
  $\mathbf{C}_{qM}^T \mathbf{C}_{qM} = \mathbf{P}_q$ has rank $\phi(q) < q$ for $q \ge 2$ and
  is therefore not invertible in $\mathbb{R}^{q \times q}$; interpreting the inverse as the
  Moore-Penrose pseudoinverse ($\mathbf{P}_q^\dagger = \mathbf{P}_q$) yields
  $\mathbf{C}_{qM} \mathbf{P}_q \mathbf{C}_{qM}^T = \mathbf{C}_{qM} \mathbf{C}_{qM}^T =
  \widetilde{\mathbf{P}}_q$, proved in `ramanujanMulProjMatrix_eq_stacked_mul_transpose`.
* In Section 3.2 (`script_RSP.tex:910-926`), when $q \nmid N$, the zero-padded weighted
  block-mean operator maps onto $\mathcal{S}_q$ and restricts to the identity on $\mathcal{S}_q$
  (`weightedBlockMeanProj_idem`), but is an oblique rather than orthogonal projection onto
  $\mathcal{S}_q$, as shown by `weightedBlockMeanProj_not_orthogonal_counterexample` ($N = 4$,
  $q = 3$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1512_08112

open Matrix
open scoped RealInnerProductSpace

/-! ### Symmetry, idempotence, rank, and exact periodicity on the base period -/

/-- The integer circulant Ramanujan matrix $\mathbf{B}_q$ is symmetric. -/
theorem ramanujanMatrix_isSymm {q : ℕ} : (ramanujanMatrix q).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ramanujanMatrix_apply_int, ramanujanMatrix_apply_int]
  have hneg : -((i.1 : ℤ) - (j.1 : ℤ)) = (j.1 : ℤ) - (i.1 : ℤ) := by ring
  rw [← hneg, ZMod.intRamanujanSum_neg_right]

/-- The Ramanujan projection matrix $\mathbf{P}_q = \mathbf{B}_q / q$ is symmetric. -/
theorem ramanujanProjMatrix_isSymm {q : ℕ} : (ramanujanProjMatrix q).IsSymm := by
  rw [ramanujanProjMatrix_def]
  exact ramanujanMatrix_isSymm.smul _

/-- Convolution square identity $\mathbf{B}_q^2 = q \mathbf{B}_q$ for the Ramanujan matrix. -/
theorem ramanujanMatrix_mul_self (q : ℕ) [NeZero q] :
    ramanujanMatrix q * ramanujanMatrix q = (q : ℝ) • ramanujanMatrix q := by
  let c : Fin q → ℝ := fun i ↦ (ZMod.intRamanujanSum q (i.1 : ℤ) : ℝ)
  have hc : ramanujanMatrix q = Matrix.circulant c := ramanujanMatrix_def q
  rw [hc, Matrix.Fin.circulant_mul]
  have hvec : Matrix.circulant c *ᵥ c = (q : ℝ) • c := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin q,
        Matrix.circulant c k j * c j =
          ((ZMod.intRamanujanSum q (j.1 : ℤ) *
            ZMod.intRamanujanSum q ((k.1 : ℤ) - (j.1 : ℤ)) : ℤ) : ℝ) := by
      intro j
      have hkj : Matrix.circulant c k j = ramanujanMatrix q k j := by rw [← hc]
      rw [hkj, ramanujanMatrix_apply_int, mul_comm]
      push_cast
      rfl
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ ((ZMod.intRamanujanSum q (j : ℤ) *
        ZMod.intRamanujanSum q ((k.1 : ℤ) - (j : ℤ)) : ℤ) : ℝ)) q]
    have hsum := congrArg (Int.cast (R := ℝ)) (ZMod.sum_intRamanujanSum_mul_sub q (k.1 : ℤ))
    simpa [c] using hsum
  rw [hvec]
  ext i j
  simp [Matrix.circulant]

/-- The Ramanujan projection matrix satisfies $\mathbf{P}_q \mathbf{P}_q = \mathbf{P}_q$. -/
theorem ramanujanProjMatrix_mul_self (q : ℕ) [NeZero q] :
    ramanujanProjMatrix q * ramanujanProjMatrix q = ramanujanProjMatrix q := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [ramanujanProjMatrix_def, smul_mul_assoc, mul_smul_comm, ramanujanMatrix_mul_self,
    smul_smul, smul_smul, mul_assoc, one_div_mul_cancel hq, mul_one]

/-- The Ramanujan projection matrix $\mathbf{P}_q$ is idempotent. -/
theorem ramanujanProjMatrix_isIdempotentElem (q : ℕ) [NeZero q] :
    IsIdempotentElem (ramanujanProjMatrix q) :=
  ramanujanProjMatrix_mul_self q

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanLin (A * B) v =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_eq_starProjection_of_symm_idem {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hSymm : P.IsSymm) (hIdem : IsIdempotentElem P)
    (hRange : S = LinearMap.range (Matrix.toEuclideanLin P))
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin P v = S.starProjection v := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [hRange]
    exact ⟨v, rfl⟩
  · intro w hw
    rw [hRange] at hw
    obtain ⟨u, rfl⟩ := hw
    have hadj : ⟪v - Matrix.toEuclideanLin P v, Matrix.toEuclideanLin P u⟫ =
        ⟪Matrix.toEuclideanLin Pᴴ (v - Matrix.toEuclideanLin P v), u⟫ := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) P u,
        ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) Pᴴ (v - Matrix.toEuclideanLin P v),
        ← Matrix.adjoint_toEuclideanCLM]
      exact (ContinuousLinearMap.adjoint_inner_left (Matrix.toEuclideanCLM (𝕜 := ℝ) P) u
        (v - Matrix.toEuclideanLin P v)).symm
    have hPH : Pᴴ = P := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSymm.eq]
    rw [hadj, hPH, map_sub, ← toEuclideanLin_mul_apply, hIdem.eq, sub_self, inner_zero_left]

/-- Every vector in `ramanujanSubspaceBase q` is fixed by `ramanujanProjMatrix q`. -/
theorem toEuclideanLin_ramanujanProjMatrix_eq_self_of_mem {q : ℕ} [NeZero q]
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∈ ramanujanSubspaceBase q) :
    Matrix.toEuclideanLin (ramanujanProjMatrix q) v = v := by
  rw [ramanujanSubspaceBase_eq_range_proj q] at hv
  obtain ⟨u, rfl⟩ := hv
  rw [← toEuclideanLin_mul_apply, ramanujanProjMatrix_mul_self]

/-- Equation (8), Section 2.3 (`script_RSP.tex:761-766`): action of $\mathbf{P}_q$ on
$\mathbb{R}^q$ coincides with the orthogonal projection onto
$\mathcal{S}_q = \mathrm{Range}(\mathbf{B}_q)$. -/
theorem toEuclideanLin_ramanujanProjMatrix_eq_starProjection (q : ℕ) [NeZero q]
    (v : EuclideanSpace ℝ (Fin q)) :
    Matrix.toEuclideanLin (ramanujanProjMatrix q) v =
      (ramanujanSubspaceBase q).starProjection v :=
  toEuclideanLin_eq_starProjection_of_symm_idem ramanujanProjMatrix_isSymm
    (ramanujanProjMatrix_isIdempotentElem q) (ramanujanSubspaceBase_eq_range_proj q) v

/-- The trace of the Ramanujan matrix $\mathbf{B}_q$ equals $q \phi(q)$. -/
theorem trace_ramanujanMatrix (q : ℕ) [NeZero q] :
    (ramanujanMatrix q).trace = (q : ℝ) * (q.totient : ℝ) := by
  simp [Matrix.trace, Matrix.diag, ramanujanMatrix_apply, ZMod.intRamanujanSum_zero_right]

/-- The trace of the Ramanujan projection matrix $\mathbf{P}_q$ equals Euler's totient
$\phi(q)$. -/
theorem trace_ramanujanProjMatrix (q : ℕ) [NeZero q] :
    (ramanujanProjMatrix q).trace = (q.totient : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [ramanujanProjMatrix_def, Matrix.trace_smul, trace_ramanujanMatrix, smul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hq, one_mul]

/-- The rank of the Ramanujan projection matrix $\mathbf{P}_q$ equals $\phi(q)$. -/
theorem rank_ramanujanProjMatrix (q : ℕ) [NeZero q] :
    (ramanujanProjMatrix q).rank = q.totient := by
  have hIdemLin : IsIdempotentElem (ramanujanProjMatrix q).toLin' := by
    change (ramanujanProjMatrix q).toLin'.comp (ramanujanProjMatrix q).toLin' =
      (ramanujanProjMatrix q).toLin'
    rw [← Matrix.toLin'_mul, ramanujanProjMatrix_mul_self]
  have htr := LinearMap.trace_eq_finrank_range_of_isIdempotentElem hIdemLin
  rw [Matrix.trace_toLin'_eq, trace_ramanujanProjMatrix] at htr
  have hrk : (ramanujanProjMatrix q).rank =
      Module.finrank ℝ (LinearMap.range (ramanujanProjMatrix q).toLin') := rfl
  exact Nat.cast_injective (R := ℝ) (hrk ▸ htr.symm)

/-- The dimension of the base Ramanujan subspace $\mathcal{S}_q \subseteq \mathbb{R}^q$ equals
$\phi(q)$. -/
theorem finrank_ramanujanSubspaceBase (q : ℕ) [NeZero q] :
    Module.finrank ℝ (ramanujanSubspaceBase q) = q.totient := by
  rw [ramanujanSubspaceBase_eq_range_proj q, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    rank_ramanujanProjMatrix]

/-- The rank of the integer circulant Ramanujan matrix $\mathbf{B}_q$ equals $\phi(q)$. -/
theorem rank_ramanujanMatrix (q : ℕ) [NeZero q] :
    (ramanujanMatrix q).rank = q.totient := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, ← ramanujanSubspaceBase_def,
    finrank_ramanujanSubspaceBase]

/-- For $q \le N$, the dimension of $\mathcal{S}_q \subseteq \mathbb{R}^N$ equals $\phi(q)$. -/
theorem finrank_ramanujanSubspace_of_le {q N : ℕ} [NeZero q] (hqN : q ≤ N) :
    Module.finrank ℝ (ramanujanSubspace q N) = q.totient := by
  have hinj : Function.Injective (periodicExtend q N ∘ₗ (ramanujanSubspaceBase q).subtype) :=
    (periodicExtend_injective_of_le hqN).comp (Submodule.subtype_injective _)
  rw [ramanujanSubspace_def, ← (ramanujanSubspaceBase q).range_subtype, ← LinearMap.range_comp,
    LinearMap.finrank_range_of_inj hinj, finrank_ramanujanSubspaceBase]

private lemma periodic_int_mul {f : ℤ → ℝ} {c : ℤ} (hc : Function.Periodic f c) (k : ℤ) :
    Function.Periodic f (k * c) := by
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    have hstep : x + ((m : ℤ) + 1) * c = x + (m : ℤ) * c + c := by ring
    rw [hstep, hc, ih]
  | pred m ih =>
    intro x
    have hstep : x + (-(m : ℤ) - 1) * c = x + (-(m : ℤ)) * c - c := by ring
    rw [hstep, hc.sub_eq, ih]

private lemma sum_ramanujanMatrix_periodic_block_eq_zero {q d : ℕ} [NeZero q] (hd_pos : 0 < d)
    (hdq : d ∣ q) (hd_lt : d < q) (i : Fin q) (r : ℕ) :
    ∑ k ∈ Finset.range (q / d),
      (ZMod.intRamanujanSum q ((i.1 : ℤ) - ((r + k * d : ℕ) : ℤ)) : ℂ) = 0 := by
  let m := q / d
  have hmd : m * d = q := Nat.div_mul_cancel hdq
  have hterm : ∀ k : ℕ,
      (ZMod.intRamanujanSum q ((i.1 : ℤ) - ((r + k * d : ℕ) : ℤ)) : ℂ) =
        ∑ u : (ZMod q)ˣ,
          ZMod.stdAddChar (((i.1 : ZMod q) - (r : ZMod q)) * (u : ZMod q)) *
            (ZMod.stdAddChar (-((d : ZMod q) * (u : ZMod q)))) ^ k := by
    intro k
    rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_eq_sum_units]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcast :
        (((i.1 : ℤ) - ((r + k * d : ℕ) : ℤ) : ℤ) : ZMod q) * (u : ZMod q) =
          ((i.1 : ZMod q) - (r : ZMod q)) * (u : ZMod q) +
            k • (-((d : ZMod q) * (u : ZMod q))) := by
      push_cast
      rw [nsmul_eq_mul]
      ring
    rw [hcast, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [← Finset.mul_sum]
  suffices hgeom : ∑ k ∈ Finset.range m,
      (ZMod.stdAddChar (-((d : ZMod q) * (u : ZMod q)))) ^ k = 0 by
    rw [hgeom, mul_zero]
  let ζ : ℂ := ZMod.stdAddChar (-((d : ZMod q) * (u : ZMod q)))
  have hpow : ζ ^ m = 1 := by
    dsimp [ζ]
    rw [← AddChar.map_nsmul_eq_pow]
    have hzero : m • (-((d : ZMod q) * (u : ZMod q))) = 0 := by
      rw [nsmul_eq_mul]
      have hmd_zmod : (m : ZMod q) * (d : ZMod q) = 0 := by
        rw [← Nat.cast_mul, hmd, ZMod.natCast_self]
      linear_combination -(u : ZMod q) * hmd_zmod
    rw [hzero, AddChar.map_zero_eq_one]
  have hne : ζ ≠ 1 := by
    intro h1
    let z : ZMod q := -((d : ZMod q) * (u : ZMod q))
    have hz1 : ZMod.stdAddChar z = 1 := h1
    have hz0 : z = 0 := by
      by_contra hz_ne
      have hsum0 : ∑ x : ZMod q, ZMod.stdAddChar (x * z) = 0 := by
        rw [AddChar.sum_mulShift z (ZMod.isPrimitive_stdAddChar q),
          ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne]
        simp
      have hsumq : ∑ x : ZMod q, ZMod.stdAddChar (x * z) = (q : ℂ) := by
        have h1_each : ∀ x : ZMod q, ZMod.stdAddChar (x * z) = 1 := by
          intro x
          have hx : x * z = x.val • z := by
            rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
          rw [hx, AddChar.map_nsmul_eq_pow, hz1, one_pow]
        simp [h1_each]
      have hq0 : (q : ℂ) = 0 := hsumq.symm.trans hsum0
      exact NeZero.ne q (Nat.cast_eq_zero.mp hq0)
    have hmul : (d : ZMod q) * (u : ZMod q) = 0 := neg_eq_zero.mp hz0
    have hd0 : (d : ZMod q) = 0 := by
      have hinv := congrArg (· * (↑u⁻¹ : ZMod q)) hmul
      simpa [mul_assoc] using hinv
    have hqdvd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).mp hd0
    exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt hqdvd
  have hmul_zero : (∑ k ∈ Finset.range m, ζ ^ k) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hpow, sub_self]
  exact (mul_eq_zero.mp hmul_zero).resolve_right (sub_ne_zero.mpr hne)

/-- Every nonzero vector in $\mathcal{S}_q \subseteq \mathbb{R}^q$, extended periodically to
$\mathbb{Z}$, has exact minimal positive period $q$. -/
theorem isExactlyPeriodicSeq_of_mem_ramanujanSubspaceBase {q : ℕ} [NeZero q]
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∈ ramanujanSubspaceBase q) (hv0 : v ≠ 0) :
    IsExactlyPeriodicSeq q (fun n : ℤ ↦ v ⟨n.natMod q, Int.natMod_lt (NeZero.ne q)⟩) := by
  let f : ℤ → ℝ := fun n ↦ v ⟨n.natMod q, Int.natMod_lt (NeZero.ne q)⟩
  have hq_pos : 0 < q := NeZero.pos q
  have hq_per : Function.Periodic f (q : ℤ) := by
    intro n
    dsimp [f]
    refine congrArg (v ·) (Fin.ext ?_)
    have hq_add : n + (q : ℤ) = n + 1 * (q : ℤ) := by ring
    simp [Int.natMod, hq_add, Int.add_mul_emod_self_right]
  rw [isExactlyPeriodicSeq_iff]
  refine ⟨hq_pos, hq_per, fun p hp1 hp_per ↦ ?_⟩
  change Function.Periodic f (p : ℤ) at hp_per
  by_contra hnot
  have hp_lt : p < q := not_le.mp hnot
  let d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp1
  have hdq : d ∣ q := Nat.gcd_dvd_right p q
  have hdp : d ∣ p := Nat.gcd_dvd_left p q
  have hd_lt : d < q := lt_of_le_of_lt (Nat.le_of_dvd hp1 hdp) hp_lt
  have hd_per : Function.Periodic f (d : ℤ) := by
    have hbez : (d : ℤ) = p.gcdA q * (p : ℤ) + p.gcdB q * (q : ℤ) := by
      have h := Nat.gcd_eq_gcd_ab p q
      linarith
    intro n
    rw [hbez, ← add_assoc, (periodic_int_mul hq_per (p.gcdB q)) _,
      (periodic_int_mul hp_per (p.gcdA q)) _]
  have hf_nat : ∀ a : ℕ, (ha : a < q) → v ⟨a, ha⟩ = f (a : ℤ) := by
    intro a ha
    dsimp [f]
    refine congrArg (v ·) (Fin.ext ?_)
    have hmod : ((a : ℤ) % (q : ℤ)).toNat = a := by
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt ha, Int.toNat_natCast]
    exact hmod.symm
  have hv_per : ∀ (r k : ℕ) (hr : r < d) (hrk : r + k * d < q),
      v ⟨r + k * d, hrk⟩ = v ⟨r, lt_trans hr hd_lt⟩ := by
    intro r k hr hrk
    rw [hf_nat _ hrk, hf_nat _ (lt_trans hr hd_lt)]
    have hcast : ((r + k * d : ℕ) : ℤ) = (r : ℤ) + (k : ℤ) * (d : ℤ) := by push_cast; ring
    rw [hcast]
    exact periodic_int_mul hd_per k r
  have hBv : Matrix.toEuclideanLin (ramanujanMatrix q) v = 0 := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.zero_apply]
    let m := q / d
    have hdm : d * m = q := Nat.mul_div_cancel' hdq
    let e : Fin d × Fin m ≃ Fin q :=
      { toFun := fun ⟨r, k⟩ ↦ ⟨r.1 + k.1 * d, by
          calc
            r.1 + k.1 * d < d + k.1 * d := Nat.add_lt_add_right r.2 _
            _ = (k.1 + 1) * d := by ring
            _ ≤ m * d := Nat.mul_le_mul_right d k.2
            _ = q := by rw [mul_comm, hdm]⟩
        invFun := fun j ↦ (⟨j.1 % d, Nat.mod_lt j.1 hd_pos⟩,
          ⟨j.1 / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith [j.2])⟩)
        left_inv := fun ⟨r, k⟩ ↦ by
          ext
          · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
          · simp [Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt r.2]
        right_inv := fun j ↦ by
          ext
          simpa [mul_comm, add_comm] using Nat.div_add_mod j.1 d }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hfactor : ∀ k : Fin m,
        ramanujanMatrix q i (e (r, k)) * v (e (r, k)) =
          v ⟨r.1, lt_trans r.2 hd_lt⟩ *
            (ZMod.intRamanujanSum q ((i.1 : ℤ) - ((r.1 + k.1 * d : ℕ) : ℤ)) : ℝ) := by
      intro k
      have he_fin : e (r, k) = ⟨r.1 + k.1 * d, (e (r, k)).2⟩ := rfl
      rw [ramanujanMatrix_apply_int]
      conv_lhs => rw [he_fin]
      rw [hv_per r.1 k.1 r.2 (e (r, k)).2, mul_comm]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hsum_zero :
        ∑ k : Fin m,
          (ZMod.intRamanujanSum q ((i.1 : ℤ) - ((r.1 + k.1 * d : ℕ) : ℤ)) : ℝ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ (ZMod.intRamanujanSum q ((i.1 : ℤ) - ((r.1 + k * d : ℕ) : ℤ)) : ℝ)) m]
      have hc := sum_ramanujanMatrix_periodic_block_eq_zero hd_pos hdq hd_lt i r.1
      exact Complex.ofReal_injective (by simpa [m] using hc)
    rw [hsum_zero, mul_zero]
  have hv_eq : v = Matrix.toEuclideanLin (ramanujanProjMatrix q) v :=
    (toEuclideanLin_ramanujanProjMatrix_eq_self_of_mem hv).symm
  rw [ramanujanProjMatrix_def, map_smul, LinearMap.smul_apply, hBv, smul_zero] at hv_eq
  exact hv0 hv_eq

/-- Every nonzero signal in $\mathcal{S}_q \subseteq \mathbb{R}^N$ of length $N \ge 2q - 1$ is
an exactly $q$-periodic finite signal (`IsExactlyPeriodicSignal`). -/
theorem isExactlyPeriodicSignal_of_mem_ramanujanSubspace {q N : ℕ} [NeZero q]
    (hqN : 2 * q - 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ramanujanSubspace q N)
    (hx0 : x ≠ 0) :
    IsExactlyPeriodicSignal q x := by
  have hx_per : IsPeriodicSignal q x :=
    (mem_periodicSubspace_iff x).mp (ramanujanSubspace_le_periodicSubspace q N hx)
  rw [mem_ramanujanSubspace_iff] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero _)
  have hseq := isExactlyPeriodicSeq_of_mem_ramanujanSubspaceBase hv hv0
  rw [isExactlyPeriodicSignal_iff]
  refine ⟨hx_per, fun p hp1 hp ↦ ?_⟩
  rw [isPeriodicSignal_iff] at hp
  by_contra hnot
  have hp_lt : p < q := not_le.mp hnot
  let f : ℤ → ℝ := fun n ↦ v ⟨n.natMod q, Int.natMod_lt (NeZero.ne q)⟩
  have hf_nat : ∀ m : ℕ, f (m : ℤ) = v ⟨m % q, Nat.mod_lt m (NeZero.pos q)⟩ := by
    intro m
    dsimp [f]
    refine congrArg (v ·) (Fin.ext ?_)
    dsimp [Int.natMod]
    rw [← Int.natCast_emod, Int.toNat_natCast]
  have hf_per_p : Function.Periodic f (p : ℤ) := by
    intro n
    let r : ℕ := n.natMod q
    have hr_lt : r < q := Int.natMod_lt (NeZero.ne q)
    have hr_mod : (r : ℤ) = n % (q : ℤ) := by
      dsimp [r, Int.natMod]
      exact Int.toNat_of_nonneg (Int.emod_nonneg n (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    have hfn : f n = f (r : ℤ) := by
      rw [hf_nat r]
      dsimp [f]
      exact congrArg (v ·) (Fin.ext (Nat.mod_eq_of_lt hr_lt).symm)
    have hfnp : f (n + (p : ℤ)) = f ((r + p : ℕ) : ℤ) := by
      dsimp [f]
      refine congrArg (v ·) (Fin.ext ?_)
      have hmod : (n + (p : ℤ)) % (q : ℤ) = ((r + p : ℕ) : ℤ) % (q : ℤ) := by
        rw [Int.add_emod, ← hr_mod]
        conv_rhs =>
          rw [Nat.cast_add, Int.add_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hr_lt]
      simp [Int.natMod, hmod]
    have hrN : r < N := by omega
    have hrpN : r + p < N := by omega
    have hstep := hp.2 r hrN hrpN
    simp only [periodicExtend_apply] at hstep
    rw [hfnp, hfn, hf_nat (r + p), hf_nat r, hstep]
  rw [isExactlyPeriodicSeq_iff] at hseq
  exact absurd (hseq.2.2 p hp1 hf_per_p) (not_le.mpr hp_lt)

/-! ### Orthogonal projection for signals of multiple-period length $N = qM$ -/

/-- Stacked matrix $\mathbf{C}_{qM} \in \mathbb{R}^{(qM) \times q}$ formed by $M$ scaled vertical
copies of $\mathbf{P}_q$. -/
noncomputable def ramanujanStackedMatrix (q M : ℕ) [NeZero q] :
    Matrix (Fin (q * M)) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    (1 / Real.sqrt (M : ℝ)) * ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ j

/-- Definition lemma for `ramanujanStackedMatrix`. -/
theorem ramanujanStackedMatrix_def (q M : ℕ) [NeZero q] :
    ramanujanStackedMatrix q M =
      Matrix.of fun i j ↦
        (1 / Real.sqrt (M : ℝ)) *
          ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ j := by
  rfl

/-- Entry formula for `ramanujanStackedMatrix`. -/
@[simp]
theorem ramanujanStackedMatrix_apply (q M : ℕ) [NeZero q]
    (i : Fin (q * M)) (j : Fin q) :
    ramanujanStackedMatrix q M i j =
      (1 / Real.sqrt (M : ℝ)) *
        ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ j := by
  rfl

/-- Section 3.1, Equations (11)–(12) (`script_RSP.tex:808-819`): block projection matrix
$\widetilde{\mathbf{P}}_q \in \mathbb{R}^{(qM) \times (qM)}$ consisting of an $M \times M$ grid of
copies of $\frac{1}{M} \mathbf{P}_q$. -/
noncomputable def ramanujanMulProjMatrix (q M : ℕ) [NeZero q] :
    Matrix (Fin (q * M)) (Fin (q * M)) ℝ :=
  Matrix.of fun i j ↦
    (1 / (M : ℝ)) *
      ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩
        ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩

/-- Definition lemma for `ramanujanMulProjMatrix`. -/
theorem ramanujanMulProjMatrix_def (q M : ℕ) [NeZero q] :
    ramanujanMulProjMatrix q M =
      Matrix.of fun i j ↦
        (1 / (M : ℝ)) *
          ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩
            ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩ := by
  rfl

/-- Entry formula for `ramanujanMulProjMatrix`. -/
@[simp]
theorem ramanujanMulProjMatrix_apply (q M : ℕ) [NeZero q]
    (i j : Fin (q * M)) :
    ramanujanMulProjMatrix q M i j =
      (1 / (M : ℝ)) *
        ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩
          ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩ := by
  rfl

private def blockIndexEquiv (q M : ℕ) [NeZero q] : Fin M × Fin q ≃ Fin (q * M) where
  toFun := fun ⟨m, r⟩ ↦ ⟨m.1 * q + r.1, by
    calc
      m.1 * q + r.1 < m.1 * q + q := Nat.add_lt_add_left r.2 _
      _ = (m.1 + 1) * q := by ring
      _ ≤ M * q := Nat.mul_le_mul_right q m.2
      _ = q * M := mul_comm M q⟩
  invFun := fun i ↦
    (⟨i.1 / q, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr (by linarith [i.2])⟩,
     ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩)
  left_inv := fun ⟨m, r⟩ ↦ by
    ext
    · simp [mul_comm m.1 q, Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt r.2]
    · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  right_inv := fun i ↦ by
    ext
    simpa [mul_comm] using Nat.div_add_mod i.1 q

/-- Gram matrix identity $\mathbf{C}_{qM}^T \mathbf{C}_{qM} = \mathbf{P}_q$. -/
theorem transpose_ramanujanStackedMatrix_mul_self (q M : ℕ) [NeZero q] [NeZero M] :
    (ramanujanStackedMatrix q M)ᵀ * ramanujanStackedMatrix q M = ramanujanProjMatrix q := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  ext a b
  rw [Matrix.mul_apply, ← Equiv.sum_comp (blockIndexEquiv q M)]
  simp only [Fintype.sum_prod_type, Matrix.transpose_apply, ramanujanStackedMatrix_apply]
  have hmod : ∀ (m : Fin M) (r : Fin q),
      ⟨(blockIndexEquiv q M (m, r)).1 % q,
        Nat.mod_lt _ (NeZero.pos q)⟩ = r := by
    intro m r
    ext
    simp [blockIndexEquiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  simp_rw [hmod]
  have hconst : ∑ _m : Fin M,
      ∑ r : Fin q,
        1 / Real.sqrt (M : ℝ) * ramanujanProjMatrix q r a *
          (1 / Real.sqrt (M : ℝ) * ramanujanProjMatrix q r b) =
      (M : ℝ) * ((1 / (M : ℝ)) * ∑ r : Fin q,
        ramanujanProjMatrix q a r * ramanujanProjMatrix q r b) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsymm : ramanujanProjMatrix q r a = ramanujanProjMatrix q a r :=
      ramanujanProjMatrix_isSymm.apply a r
    rw [hsymm]
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_nonneg
    calc
      1 / Real.sqrt (M : ℝ) * ramanujanProjMatrix q a r *
          (1 / Real.sqrt (M : ℝ) * ramanujanProjMatrix q r b) =
        (1 / (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ))) *
          (ramanujanProjMatrix q a r * ramanujanProjMatrix q r b) := by ring
      _ = 1 / (M : ℝ) * (ramanujanProjMatrix q a r * ramanujanProjMatrix q r b) := by rw [hsq]
  rw [hconst, ← mul_assoc, mul_one_div_cancel hM0, one_mul, ← Matrix.mul_apply,
    ramanujanProjMatrix_mul_self]

/-- Right projection invariance $\mathbf{C}_{qM} \mathbf{P}_q = \mathbf{C}_{qM}$. -/
theorem ramanujanStackedMatrix_mul_proj (q M : ℕ) [NeZero q] :
    ramanujanStackedMatrix q M * ramanujanProjMatrix q = ramanujanStackedMatrix q M := by
  ext i j
  simp only [Matrix.mul_apply, ramanujanStackedMatrix_apply, mul_assoc, ← Finset.mul_sum]
  rw [← Matrix.mul_apply, ramanujanProjMatrix_mul_self]

/-- Equation (11) (`script_RSP.tex:808-819`): factorization
$\widetilde{\mathbf{P}}_q = \mathbf{C}_{qM} \mathbf{C}_{qM}^T$. -/
theorem ramanujanMulProjMatrix_eq_stacked_mul_transpose (q M : ℕ) [NeZero q] :
    ramanujanMulProjMatrix q M =
      ramanujanStackedMatrix q M * (ramanujanStackedMatrix q M)ᵀ := by
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_nonneg
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ramanujanStackedMatrix_apply,
    ramanujanMulProjMatrix_apply]
  have hterm : ∀ k : Fin q,
      1 / Real.sqrt (M : ℝ) *
        ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ k *
        (1 / Real.sqrt (M : ℝ) *
          ramanujanProjMatrix q ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩ k) =
      1 / (M : ℝ) *
        (ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ k *
          ramanujanProjMatrix q k ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩) := by
    intro k
    have hsymm :
        ramanujanProjMatrix q ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩ k =
          ramanujanProjMatrix q k ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩ :=
      ramanujanProjMatrix_isSymm.apply k ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩
    rw [hsymm]
    calc
      1 / Real.sqrt (M : ℝ) *
          ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ k *
          (1 / Real.sqrt (M : ℝ) *
            ramanujanProjMatrix q k ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩) =
        1 / (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) *
          (ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ k *
            ramanujanProjMatrix q k ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩) := by ring
      _ = 1 / (M : ℝ) *
          (ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ k *
            ramanujanProjMatrix q k ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩) := by rw [hsq]
  simp_rw [hterm, ← Finset.mul_sum, ← Matrix.mul_apply, ramanujanProjMatrix_mul_self]

/-- The multiple-period block projection matrix $\widetilde{\mathbf{P}}_q$ is symmetric. -/
theorem ramanujanMulProjMatrix_isSymm (q M : ℕ) [NeZero q] :
    (ramanujanMulProjMatrix q M).IsSymm := by
  rw [ramanujanMulProjMatrix_eq_stacked_mul_transpose]
  change (ramanujanStackedMatrix q M * (ramanujanStackedMatrix q M)ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The multiple-period block projection matrix satisfies
$\widetilde{\mathbf{P}}_q^2 = \widetilde{\mathbf{P}}_q$. -/
theorem ramanujanMulProjMatrix_mul_self (q M : ℕ) [NeZero q] [NeZero M] :
    ramanujanMulProjMatrix q M * ramanujanMulProjMatrix q M = ramanujanMulProjMatrix q M := by
  rw [ramanujanMulProjMatrix_eq_stacked_mul_transpose]
  calc
    ramanujanStackedMatrix q M * (ramanujanStackedMatrix q M)ᵀ *
        (ramanujanStackedMatrix q M * (ramanujanStackedMatrix q M)ᵀ) =
      ramanujanStackedMatrix q M *
        ((ramanujanStackedMatrix q M)ᵀ * ramanujanStackedMatrix q M) *
        (ramanujanStackedMatrix q M)ᵀ := by
      simp [Matrix.mul_assoc]
    _ = ramanujanStackedMatrix q M * ramanujanProjMatrix q *
        (ramanujanStackedMatrix q M)ᵀ := by
      rw [transpose_ramanujanStackedMatrix_mul_self]
    _ = ramanujanStackedMatrix q M * (ramanujanStackedMatrix q M)ᵀ := by
      rw [ramanujanStackedMatrix_mul_proj]

/-- The multiple-period block projection matrix $\widetilde{\mathbf{P}}_q$ is idempotent. -/
theorem ramanujanMulProjMatrix_isIdempotentElem (q M : ℕ) [NeZero q] [NeZero M] :
    IsIdempotentElem (ramanujanMulProjMatrix q M) :=
  ramanujanMulProjMatrix_mul_self q M

private lemma toEuclideanLin_ramanujanStackedMatrix_eq_periodicExtend
    (q M : ℕ) [NeZero q] (u : EuclideanSpace ℝ (Fin q)) :
    Matrix.toEuclideanLin (ramanujanStackedMatrix q M) u =
      (1 / Real.sqrt (M : ℝ)) •
        periodicExtend q (q * M) (Matrix.toEuclideanLin (ramanujanProjMatrix q) u) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_assoc,
    ← Finset.mul_sum]

/-- The column range of $\mathbf{C}_{qM}$ equals $\mathcal{S}_q \subseteq \mathbb{R}^{qM}$. -/
theorem range_toEuclideanLin_ramanujanStackedMatrix_eq (q M : ℕ) [NeZero q] [NeZero M] :
    LinearMap.range (Matrix.toEuclideanLin (ramanujanStackedMatrix q M)) =
      ramanujanSubspace q (q * M) := by
  have hsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos M))
  ext x
  rw [LinearMap.mem_range, mem_ramanujanSubspace_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rw [toEuclideanLin_ramanujanStackedMatrix_eq_periodicExtend, ← map_smul]
    refine ⟨(1 / Real.sqrt (M : ℝ)) • Matrix.toEuclideanLin (ramanujanProjMatrix q) u, ?_, rfl⟩
    apply Submodule.smul_mem
    rw [ramanujanSubspaceBase_eq_range_proj q]
    exact ⟨u, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [ramanujanSubspaceBase_eq_range_proj q] at hv
    obtain ⟨u, rfl⟩ := hv
    refine ⟨Real.sqrt (M : ℝ) • u, ?_⟩
    rw [toEuclideanLin_ramanujanStackedMatrix_eq_periodicExtend, map_smul, map_smul, smul_smul,
      one_div_mul_cancel hsqrt_ne, one_smul]

/-- The column range of $\widetilde{\mathbf{P}}_q$ equals
$\mathcal{S}_q \subseteq \mathbb{R}^{qM}$. -/
theorem range_toEuclideanLin_ramanujanMulProjMatrix_eq (q M : ℕ) [NeZero q] [NeZero M] :
    LinearMap.range (Matrix.toEuclideanLin (ramanujanMulProjMatrix q M)) =
      ramanujanSubspace q (q * M) := by
  rw [← range_toEuclideanLin_ramanujanStackedMatrix_eq]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [ramanujanMulProjMatrix_eq_stacked_mul_transpose, toEuclideanLin_mul_apply]
    exact ⟨Matrix.toEuclideanLin (ramanujanStackedMatrix q M)ᵀ y, rfl⟩
  · rintro ⟨u, rfl⟩
    have hC : ramanujanMulProjMatrix q M * ramanujanStackedMatrix q M =
        ramanujanStackedMatrix q M := by
      rw [ramanujanMulProjMatrix_eq_stacked_mul_transpose, Matrix.mul_assoc,
        transpose_ramanujanStackedMatrix_mul_self, ramanujanStackedMatrix_mul_proj]
    refine ⟨Matrix.toEuclideanLin (ramanujanStackedMatrix q M) u, ?_⟩
    rw [← toEuclideanLin_mul_apply, hC]

/-- The dimension of $\mathcal{S}_q \subseteq \mathbb{R}^{qM}$ equals $\phi(q)$. -/
theorem finrank_ramanujanSubspace_mul (q M : ℕ) [NeZero q] [NeZero M] :
    Module.finrank ℝ (ramanujanSubspace q (q * M)) = q.totient :=
  finrank_ramanujanSubspace_of_le (Nat.le_mul_of_pos_right q (NeZero.pos M))

/-- Equation (13) (`script_RSP.tex:823-825`): action of $\widetilde{\mathbf{P}}_q$ on
$\mathbb{R}^{qM}$ coincides with the orthogonal projection onto
$\mathcal{S}_q \subseteq \mathbb{R}^{qM}$. -/
theorem toEuclideanLin_ramanujanMulProjMatrix_eq_starProjection
    (q M : ℕ) [NeZero q] [NeZero M] (x : EuclideanSpace ℝ (Fin (q * M))) :
    Matrix.toEuclideanLin (ramanujanMulProjMatrix q M) x =
      (ramanujanSubspace q (q * M)).starProjection x :=
  toEuclideanLin_eq_starProjection_of_symm_idem (ramanujanMulProjMatrix_isSymm q M)
    (ramanujanMulProjMatrix_isIdempotentElem q M)
    (range_toEuclideanLin_ramanujanMulProjMatrix_eq q M).symm x

/-- Index bound $m q + i < q M$ for the $m$-th block of length $q$ inside $\mathbb{R}^{qM}$. -/
theorem block_index_lt {q M : ℕ} (m : Fin M) (i : Fin q) : m.1 * q + i.1 < q * M := by
  calc
    m.1 * q + i.1 < m.1 * q + q := Nat.add_lt_add_left i.2 _
    _ = (m.1 + 1) * q := by ring
    _ ≤ M * q := Nat.mul_le_mul_right q m.2
    _ = q * M := mul_comm M q

/-- Equation (14) (`script_RSP.tex:838-848`): extraction of the $m$-th length-$q$ block
$\mathbf{x}^{(m)} \in \mathbb{R}^q$ from a signal $\mathbf{x} \in \mathbb{R}^{qM}$. -/
noncomputable def signalBlock (q M : ℕ)
    (x : EuclideanSpace ℝ (Fin (q * M))) (m : Fin M) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i : Fin q ↦ x ⟨m.1 * q + i.1, block_index_lt m i⟩

/-- Definition lemma for `signalBlock`. -/
theorem signalBlock_def (q M : ℕ)
    (x : EuclideanSpace ℝ (Fin (q * M))) (m : Fin M) :
    signalBlock q M x m =
      WithLp.toLp 2 fun i : Fin q ↦ x ⟨m.1 * q + i.1, block_index_lt m i⟩ := by
  rfl

/-- Coordinate formula for `signalBlock`. -/
@[simp]
theorem signalBlock_apply (q M : ℕ)
    (x : EuclideanSpace ℝ (Fin (q * M))) (m : Fin M) (i : Fin q) :
    signalBlock q M x m i = x ⟨m.1 * q + i.1, block_index_lt m i⟩ := by
  rfl

/-- Arithmetic mean $\mathbf{s} = \frac{1}{M} \sum_{m=1}^M \mathbf{x}^{(m)} \in \mathbb{R}^q$
of the $M$ length-$q$ blocks of $\mathbf{x} \in \mathbb{R}^{qM}$. -/
noncomputable def blockMean (q M : ℕ)
    (x : EuclideanSpace ℝ (Fin (q * M))) : EuclideanSpace ℝ (Fin q) :=
  (1 / (M : ℝ)) • ∑ m : Fin M, signalBlock q M x m

/-- Definition lemma for `blockMean`. -/
theorem blockMean_def (q M : ℕ)
    (x : EuclideanSpace ℝ (Fin (q * M))) :
    blockMean q M x = (1 / (M : ℝ)) • ∑ m : Fin M, signalBlock q M x m := by
  rfl

/-- Coordinate formula for `blockMean`. -/
@[simp]
theorem blockMean_apply (q M : ℕ)
    (x : EuclideanSpace ℝ (Fin (q * M))) (i : Fin q) :
    blockMean q M x i =
      (1 / (M : ℝ)) * ∑ m : Fin M, x ⟨m.1 * q + i.1, block_index_lt m i⟩ := by
  simp [blockMean_def, PiLp.smul_apply]

/-- Theorem 1, Equations (14), (16) (`script_RSP.tex:836-865`): the orthogonal projection of
$\mathbf{x} \in \mathbb{R}^{qM}$ onto $\mathcal{S}_q$ equals the $M$-fold periodic extension of
$\mathbf{P}_q \mathbf{s}$, where $\mathbf{s}$ is the mean of the $M$ length-$q$ blocks of
$\mathbf{x}$. -/
theorem starProjection_ramanujanSubspace_mul_eq_periodicExtend_blockMean
    (q M : ℕ) [NeZero q] [NeZero M] (x : EuclideanSpace ℝ (Fin (q * M))) :
    (ramanujanSubspace q (q * M)).starProjection x =
      periodicExtend q (q * M)
        (Matrix.toEuclideanLin (ramanujanProjMatrix q) (blockMean q M x)) := by
  rw [← toEuclideanLin_ramanujanMulProjMatrix_eq_starProjection]
  ext i
  simp only [periodicExtend_apply]
  have lhs_eq :
      (Matrix.toEuclideanLin (ramanujanMulProjMatrix q M) x) i =
        ∑ j : Fin (q * M),
          1 / (M : ℝ) *
            ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩
              ⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩ * x j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [lhs_eq, ← Equiv.sum_comp (blockIndexEquiv q M)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have rhs_eq :
      (Matrix.toEuclideanLin (ramanujanProjMatrix q) (blockMean q M x))
          ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ =
        ∑ r : Fin q,
          ramanujanProjMatrix q ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ r *
            blockMean q M x r := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [rhs_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [blockMean_apply, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmod :
      (⟨(blockIndexEquiv q M (m, r)).1 % q,
        Nat.mod_lt _ (NeZero.pos q)⟩ : Fin q) = r := by
    ext
    simp [blockIndexEquiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  have hidx : blockIndexEquiv q M (m, r) = ⟨m.1 * q + r.1, block_index_lt m r⟩ := rfl
  rw [hmod, hidx]
  ring

/-! ### Zero-padded weighted block-mean operator for arbitrary signal length -/

/-- Agreement between the integer ceiling formula $(N + q - 1) / q$ and $\lceil N / q \rceil$
over $\mathbb{R}$ for $q \ge 1$. -/
theorem ceil_div_eq (q N : ℕ) [NeZero q] :
    ⌈(N : ℝ) / (q : ℝ)⌉₊ = (N + q - 1) / q := by
  have hq_pos : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hdiv : (q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · let k := (N - 1) / q
    have hNq : (N + q - 1) / q = k + 1 := by
      have heq : N + q - 1 = (N - 1) + q := by omega
      rw [heq, Nat.add_div_right _ hq_pos]
    rw [hNq, Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    constructor
    · simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [lt_div_iff₀ hqR, ← Nat.cast_mul]
      exact Nat.cast_lt.mpr (lt_of_le_of_lt (Nat.div_mul_le_self (N - 1) q) (by omega))
    · rw [div_le_iff₀ hqR, ← Nat.cast_mul]
      have hlt : N - 1 < (k + 1) * q := by
        simpa [mul_comm] using Nat.lt_mul_div_succ (N - 1) hq_pos
      have hle : N ≤ (k + 1) * q := by
        have h1 : N - 1 + 1 ≤ (k + 1) * q := hlt
        rwa [Nat.sub_add_cancel hN_pos] at h1
      exact Nat.cast_le.mpr hle

/-- Zero-padding of $\mathbf{x} \in \mathbb{R}^N$ to length $q M$ where
$M = (N + q - 1) / q = \lceil N / q \rceil$. -/
noncomputable def zeroPadSignal (q N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (q * ((N + q - 1) / q))) :=
  WithLp.toLp 2 fun i : Fin (q * ((N + q - 1) / q)) ↦
    if hi : i.1 < N then x ⟨i.1, hi⟩ else 0

/-- Definition lemma for `zeroPadSignal`. -/
theorem zeroPadSignal_def (q N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    zeroPadSignal q N x =
      WithLp.toLp 2 fun i : Fin (q * ((N + q - 1) / q)) ↦
        if hi : i.1 < N then x ⟨i.1, hi⟩ else 0 := by
  rfl

/-- Coordinate formula for `zeroPadSignal`. -/
@[simp]
theorem zeroPadSignal_apply (q N : ℕ) (x : EuclideanSpace ℝ (Fin N))
    (i : Fin (q * ((N + q - 1) / q))) :
    zeroPadSignal q N x i = if hi : i.1 < N then x ⟨i.1, hi⟩ else 0 := by
  rfl

private lemma ceilDiv_bounds {q N : ℕ} [NeZero q] (hqN : q ≤ N) :
    1 ≤ (N + q - 1) / q ∧
      q * (((N + q - 1) / q) - 1) < N ∧
      N ≤ q * ((N + q - 1) / q) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hN_pos : 0 < N := lt_of_lt_of_le hq_pos hqN
  have heq : (N + q - 1) / q = (N - 1) / q + 1 := by
    have h1 : N + q - 1 = (N - 1) + q := by omega
    rw [h1, Nat.add_div_right _ hq_pos]
  rw [heq]
  refine ⟨Nat.le_add_left 1 _, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact lt_of_le_of_lt (Nat.mul_div_le (N - 1) q) (by omega)
  · have hlt := Nat.lt_mul_div_succ (N - 1) hq_pos
    have hle : N - 1 + 1 ≤ q * ((N - 1) / q + 1) := hlt
    rwa [Nat.sub_add_cancel hN_pos] at hle

/-- Number $\tilde{N} = qM - N < q$ of trailing zeros appended by `zeroPadSignal` when
$q \le N$. -/
def zeroPadCount (q N : ℕ) [NeZero q] (hqN : q ≤ N) : Fin q :=
  ⟨q * ((N + q - 1) / q) - N, by
    obtain ⟨hM1, hlow, _⟩ := ceilDiv_bounds hqN
    have hmul : q * ((N + q - 1) / q) = q * (((N + q - 1) / q) - 1) + q := by
      calc
        q * ((N + q - 1) / q) = q * ((((N + q - 1) / q) - 1) + 1) := by
          rw [Nat.sub_add_cancel hM1]
        _ = q * (((N + q - 1) / q) - 1) + q := by ring
    omega⟩

/-- Underlying natural-number value of `zeroPadCount`. -/
@[simp]
theorem zeroPadCount_val (q N : ℕ) [NeZero q] (hqN : q ≤ N) :
    (zeroPadCount q N hqN).1 = q * ((N + q - 1) / q) - N := by
  rfl

private lemma sub_zeroPadCount_eq {q N : ℕ} [NeZero q] (hqN : q ≤ N) :
    q - (zeroPadCount q N hqN).1 = N - q * (((N + q - 1) / q) - 1) := by
  rw [zeroPadCount_val]
  obtain ⟨hM1, hlow, hhigh⟩ := ceilDiv_bounds hqN
  have hmul : q * ((N + q - 1) / q) = q * (((N + q - 1) / q) - 1) + q := by
    calc
      q * ((N + q - 1) / q) = q * ((((N + q - 1) / q) - 1) + 1) := by
        rw [Nat.sub_add_cancel hM1]
      _ = q * (((N + q - 1) / q) - 1) + q := by ring
  omega

/-- Weighted block mean $\mathbf{s} = \sum_{m=1}^M \mathbf{W} \mathbf{x}^{(m)} \in \mathbb{R}^q$
of the zero-padded signal $\tilde{\mathbf{x}}$ for $q \le N$, where the first $q - \tilde{N}$
entries are weighted by $1 / M$ and the remaining $\tilde{N}$ entries are weighted by
$1 / (M - 1)$. -/
noncomputable def weightedBlockMean (q N : ℕ) [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin q) :=
  let M := (N + q - 1) / q
  WithLp.toLp 2 fun r : Fin q ↦
    (if r.1 < q - (zeroPadCount q N hqN).1 then (1 / (M : ℝ)) else (1 / ((M - 1 : ℕ) : ℝ))) *
      ∑ m : Fin M, signalBlock q M (zeroPadSignal q N x) m r

/-- Definition lemma for `weightedBlockMean`. -/
theorem weightedBlockMean_def (q N : ℕ) [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedBlockMean q N hqN x =
      let M := (N + q - 1) / q
      WithLp.toLp 2 fun r : Fin q ↦
        (if r.1 < q - (zeroPadCount q N hqN).1 then (1 / (M : ℝ))
          else (1 / ((M - 1 : ℕ) : ℝ))) *
          ∑ m : Fin M, signalBlock q M (zeroPadSignal q N x) m r := by
  rfl

/-- Coordinate formula for `weightedBlockMean`. -/
@[simp]
theorem weightedBlockMean_apply (q N : ℕ) [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) (r : Fin q) :
    weightedBlockMean q N hqN x r =
      let M := (N + q - 1) / q
      (if r.1 < q - (zeroPadCount q N hqN).1 then (1 / (M : ℝ)) else (1 / ((M - 1 : ℕ) : ℝ))) *
        ∑ m : Fin M, signalBlock q M (zeroPadSignal q N x) m r := by
  rfl

/-- Zero-padded weighted block-mean projection operator mapping $\mathbf{x} \in \mathbb{R}^N$
into $\mathcal{S}_q \subseteq \mathbb{R}^N$ by projecting `weightedBlockMean q N hqN x` via
$\mathbf{P}_q$ and preserving the first $N$ periodic entries. -/
noncomputable def weightedBlockMeanProj (q N : ℕ) [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  periodicExtend q N
    (Matrix.toEuclideanLin (ramanujanProjMatrix q) (weightedBlockMean q N hqN x))

/-- Definition lemma for `weightedBlockMeanProj`. -/
theorem weightedBlockMeanProj_def (q N : ℕ) [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedBlockMeanProj q N hqN x =
      periodicExtend q N
        (Matrix.toEuclideanLin (ramanujanProjMatrix q) (weightedBlockMean q N hqN x)) := by
  rfl

/-- Coordinate formula for `weightedBlockMeanProj`. -/
@[simp]
theorem weightedBlockMeanProj_apply (q N : ℕ) [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    weightedBlockMeanProj q N hqN x i =
      (Matrix.toEuclideanLin (ramanujanProjMatrix q) (weightedBlockMean q N hqN x))
        ⟨i.1 % q, Nat.mod_lt i.1 (NeZero.pos q)⟩ := by
  rw [weightedBlockMeanProj_def, periodicExtend_apply]

/-- For every signal $\mathbf{x} \in \mathbb{R}^N$ with $q \le N$,
`weightedBlockMeanProj q N hqN x` lies in $\mathcal{S}_q \subseteq \mathbb{R}^N$. -/
theorem weightedBlockMeanProj_mem_ramanujanSubspace {q N : ℕ} [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedBlockMeanProj q N hqN x ∈ ramanujanSubspace q N := by
  rw [weightedBlockMeanProj_def, mem_ramanujanSubspace_iff]
  refine ⟨Matrix.toEuclideanLin (ramanujanProjMatrix q) (weightedBlockMean q N hqN x), ?_, rfl⟩
  rw [ramanujanSubspaceBase_eq_range_proj q]
  exact ⟨weightedBlockMean q N hqN x, rfl⟩

/-- The weighted block mean recovers the exact period-$q$ generator of any $q$-periodic signal
`periodicExtend q N v` whenever $q \le N$. -/
theorem weightedBlockMean_periodicExtend {q N : ℕ} [NeZero q] (hqN : q ≤ N)
    (v : EuclideanSpace ℝ (Fin q)) :
    weightedBlockMean q N hqN (periodicExtend q N v) = v := by
  obtain ⟨hM1, hlow, _⟩ := ceilDiv_bounds hqN
  let M := (N + q - 1) / q
  ext r
  rw [weightedBlockMean_apply, sub_zeroPadCount_eq hqN]
  change (if r.1 < N - q * (M - 1) then (1 / (M : ℝ)) else (1 / ((M - 1 : ℕ) : ℝ))) *
      ∑ m : Fin M, signalBlock q M (zeroPadSignal q N (periodicExtend q N v)) m r = v r
  by_cases hr : r.1 < N - q * (M - 1)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    have hall : ∀ m : Fin M,
        signalBlock q M (zeroPadSignal q N (periodicExtend q N v)) m r = v r := by
      intro m
      have hm_lt : m.1 * q + r.1 < N := by
        have hm_le : m.1 ≤ M - 1 := by omega
        calc
          m.1 * q + r.1 ≤ (M - 1) * q + r.1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right q hm_le) _
          _ = q * (M - 1) + r.1 := by ring
          _ < q * (M - 1) + (N - q * (M - 1)) := Nat.add_lt_add_left hr _
          _ = N := Nat.add_sub_of_le (le_of_lt hlow)
      rw [signalBlock_apply, zeroPadSignal_apply]
      dsimp only
      split_ifs
      rw [periodicExtend_apply]
      refine congrArg (v ·) (Fin.ext ?_)
      simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
    simp_rw [hall]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hM0, one_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    have hr_ge : N - q * (M - 1) ≤ r.1 := not_lt.mp hr
    have hM2 : 2 ≤ M := by
      have hrq : r.1 < q := r.2
      by_contra hlt2
      have hM_eq : M = 1 := by omega
      have hq0 : q * (M - 1) = 0 := by rw [hM_eq]; simp
      omega
    let lastM : Fin M := ⟨M - 1, by omega⟩
    have hsum :
        ∑ m : Fin M, signalBlock q M (zeroPadSignal q N (periodicExtend q N v)) m r =
          ((M - 1 : ℕ) : ℝ) * v r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastM)]
      have hlast :
          signalBlock q M (zeroPadSignal q N (periodicExtend q N v)) lastM r = 0 := by
        rw [signalBlock_apply, zeroPadSignal_apply]
        dsimp only
        have hgeN : ¬ (lastM.1 * q + r.1 < N) := by
          have : lastM.1 * q = q * (M - 1) := mul_comm (M - 1) q
          omega
        split_ifs
        rfl
      have hprev : ∀ m ∈ Finset.univ.erase lastM,
          signalBlock q M (zeroPadSignal q N (periodicExtend q N v)) m r = v r := by
        intro m hm_mem
        have hm_ne : m.1 ≠ M - 1 := by
          intro heq
          exact (Finset.mem_erase.mp hm_mem).1 (Fin.ext heq)
        have hm_lt1 : m.1 < M - 1 := by omega
        have hm_ltN : m.1 * q + r.1 < N := by
          have hm_le : m.1 + 1 ≤ M - 1 := hm_lt1
          calc
            m.1 * q + r.1 < m.1 * q + q := Nat.add_lt_add_left r.2 _
            _ = (m.1 + 1) * q := by ring
            _ ≤ (M - 1) * q := Nat.mul_le_mul_right q hm_le
            _ = q * (M - 1) := mul_comm _ _
            _ < N := hlow
        rw [signalBlock_apply, zeroPadSignal_apply]
        dsimp only
        split_ifs
        rw [periodicExtend_apply]
        refine congrArg (v ·) (Fin.ext ?_)
        simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
      rw [hlast, zero_add, Finset.sum_congr rfl hprev, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ lastM), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hM1_ne : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum, ← mul_assoc, one_div_mul_cancel hM1_ne, one_mul]

/-- Every element of $\mathcal{S}_q \subseteq \mathbb{R}^N$ is fixed by `weightedBlockMeanProj`
whenever $q \le N$. -/
theorem weightedBlockMeanProj_eq_self_of_mem {q N : ℕ} [NeZero q] (hqN : q ≤ N)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ ramanujanSubspace q N) :
    weightedBlockMeanProj q N hqN y = y := by
  rw [mem_ramanujanSubspace_iff] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  rw [weightedBlockMeanProj_def, weightedBlockMean_periodicExtend hqN v,
    toEuclideanLin_ramanujanProjMatrix_eq_self_of_mem hv]

/-- The zero-padded weighted block-mean operator is idempotent on $\mathbb{R}^N$ for all
$q \le N$. -/
theorem weightedBlockMeanProj_idem {q N : ℕ} [NeZero q] (hqN : q ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    weightedBlockMeanProj q N hqN (weightedBlockMeanProj q N hqN x) =
      weightedBlockMeanProj q N hqN x :=
  weightedBlockMeanProj_eq_self_of_mem hqN (weightedBlockMeanProj_mem_ramanujanSubspace hqN x)

/-- When $q \mid N$ with $q \le N$, `weightedBlockMeanProj` coincides with the exact orthogonal
projection onto $\mathcal{S}_q \subseteq \mathbb{R}^N$. -/
theorem weightedBlockMeanProj_eq_starProjection_of_dvd {q N : ℕ} [NeZero q] (hqN : q ≤ N)
    (hdvd : q ∣ N) (x : EuclideanSpace ℝ (Fin N)) :
    weightedBlockMeanProj q N hqN x = (ramanujanSubspace q N).starProjection x := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have : 0 < q := NeZero.pos q
    omega
  have : NeZero k := ⟨by omega⟩
  have hM_eq : (q * k + q - 1) / q = k := by
    rw [← ceil_div_eq q (q * k), Nat.cast_mul,
      mul_div_cancel_left₀ (k : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne q)), Nat.ceil_natCast]
  have hwmean : weightedBlockMean q (q * k) hqN x = blockMean q k x := by
    ext r
    rw [weightedBlockMean_apply, sub_zeroPadCount_eq hqN, blockMean_apply]
    dsimp only
    have hr_lt : r.1 < q * k - q * (((q * k + q - 1) / q) - 1) := by
      rw [hM_eq]
      have hdiff : q * k - q * (k - 1) = q := by
        calc
          q * k - q * (k - 1) = q * ((k - 1) + 1) - q * (k - 1) := by
            rw [Nat.sub_add_cancel hk_pos]
          _ = q * (k - 1) + q - q * (k - 1) := by rw [mul_add, mul_one]
          _ = q := Nat.add_sub_cancel_left _ _
      rw [hdiff]
      exact r.2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_lt h]
    have hsum_eq :
        (∑ m : Fin ((q * k + q - 1) / q),
          signalBlock q ((q * k + q - 1) / q) (zeroPadSignal q (q * k) x) m r) =
        ∑ m : Fin k, x ⟨m.1 * q + r.1, block_index_lt m r⟩ := by
      rw [← Equiv.sum_comp (finCongr hM_eq).symm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [signalBlock_apply, zeroPadSignal_apply]
      dsimp only
      have hm_val : ((finCongr hM_eq).symm m).1 = m.1 := rfl
      have hm_lt : ((finCongr hM_eq).symm m).1 * q + r.1 < q * k := by
        rw [hm_val]
        exact block_index_lt m r
      split_ifs
      exact congrArg (x ·) (Fin.ext (by simp))
    rw [hsum_eq, hM_eq]
  rw [weightedBlockMeanProj_def, hwmean,
    starProjection_ramanujanSubspace_mul_eq_periodicExtend_blockMean]

/-- Counterexample ($N = 4$, $q = 3$, $\mathbf{x} = (1, 0, 0, 0)$) demonstrating that when
$q \nmid N$, `weightedBlockMeanProj` is an oblique rather than orthogonal projection onto
$\mathcal{S}_q$: the residual $\mathbf{x} - \mathbf{y}$ is not orthogonal to $\mathbf{y}$
($\langle \mathbf{x} - \mathbf{y}, \mathbf{y} \rangle = 1 / 18 \ne 0$) and the Pythagorean
identity fails ($\|\mathbf{y}\|^2 + \|\mathbf{x} - \mathbf{y}\|^2 \ne \|\mathbf{x}\|^2$). -/
theorem weightedBlockMeanProj_not_orthogonal_counterexample :
    let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 4) := weightedBlockMeanProj 3 4 (by omega) x
    ⟪x - y, y⟫ = (1 : ℝ) / 18 ∧
      ⟪x - y, y⟫ ≠ 0 ∧
      ‖y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ ‖x‖ ^ 2 := by
  intro x y
  have hx0 : x 0 = 1 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hx2 : x 2 = 0 := by simp [x]
  have hx3 : x 3 = 0 := by simp [x]
  have hc3 : ∀ n : ℤ, ZMod.intRamanujanSum 3 n = if (3 : ℤ) ∣ n then 2 else -1 :=
    fun n ↦ by simpa using intRamanujanSum_prime Nat.prime_three n
  let s := weightedBlockMean 3 4 (by omega) x
  have hs0 : s 0 = 1 / 2 := by
    change weightedBlockMean 3 4 (by omega) x 0 = 1 / 2
    rw [weightedBlockMean_apply, zeroPadCount_val]
    change (if (0 : ℕ) < 3 - (3 * 2 - 4) then (1 / (2 : ℝ)) else (1 / ((2 - 1 : ℕ) : ℝ))) *
      ∑ m : Fin 2, signalBlock 3 2 (zeroPadSignal 3 4 x) m 0 = 1 / 2
    rw [Fin.sum_univ_two]
    simp only [signalBlock_apply, zeroPadSignal_apply]
    norm_num [hx0, hx3]
  have hs1 : s 1 = 0 := by
    change weightedBlockMean 3 4 (by omega) x 1 = 0
    rw [weightedBlockMean_apply, zeroPadCount_val]
    change (if (1 : ℕ) < 3 - (3 * 2 - 4) then (1 / (2 : ℝ)) else (1 / ((2 - 1 : ℕ) : ℝ))) *
      ∑ m : Fin 2, signalBlock 3 2 (zeroPadSignal 3 4 x) m 1 = 0
    rw [Fin.sum_univ_two]
    simp only [signalBlock_apply, zeroPadSignal_apply]
    norm_num [hx1]
  have hs2 : s 2 = 0 := by
    change weightedBlockMean 3 4 (by omega) x 2 = 0
    rw [weightedBlockMean_apply, zeroPadCount_val]
    change (if (2 : ℕ) < 3 - (3 * 2 - 4) then (1 / (2 : ℝ)) else (1 / ((2 - 1 : ℕ) : ℝ))) *
      ∑ m : Fin 2, signalBlock 3 2 (zeroPadSignal 3 4 x) m 2 = 0
    rw [Fin.sum_univ_two]
    simp only [signalBlock_apply, zeroPadSignal_apply]
    norm_num [hx2]
  let P3s := Matrix.toEuclideanLin (ramanujanProjMatrix 3) s
  have hP0 : P3s 0 = 1 / 3 := by
    change (Matrix.toEuclideanLin (ramanujanProjMatrix 3) s) 0 = 1 / 3
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, ramanujanProjMatrix_apply, ramanujanMatrix_apply_int, hc3]
    rw [hs0, hs1, hs2]
    norm_num
  have hP1 : P3s 1 = -1 / 6 := by
    change (Matrix.toEuclideanLin (ramanujanProjMatrix 3) s) 1 = -1 / 6
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, ramanujanProjMatrix_apply, ramanujanMatrix_apply_int, hc3]
    rw [hs0, hs1, hs2]
    norm_num
  have hP2 : P3s 2 = -1 / 6 := by
    change (Matrix.toEuclideanLin (ramanujanProjMatrix 3) s) 2 = -1 / 6
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, ramanujanProjMatrix_apply, ramanujanMatrix_apply_int, hc3]
    rw [hs0, hs1, hs2]
    norm_num
  have hy0 : y 0 = 1 / 3 := by
    change weightedBlockMeanProj 3 4 (by omega) x 0 = 1 / 3
    rw [weightedBlockMeanProj_apply]
    exact hP0
  have hy1 : y 1 = -1 / 6 := by
    change weightedBlockMeanProj 3 4 (by omega) x 1 = -1 / 6
    rw [weightedBlockMeanProj_apply]
    exact hP1
  have hy2 : y 2 = -1 / 6 := by
    change weightedBlockMeanProj 3 4 (by omega) x 2 = -1 / 6
    rw [weightedBlockMeanProj_apply]
    exact hP2
  have hy3 : y 3 = 1 / 3 := by
    change weightedBlockMeanProj 3 4 (by omega) x 3 = 1 / 3
    rw [weightedBlockMeanProj_apply]
    exact hP0
  have hinner : ⟪x - y, y⟫ = (1 : ℝ) / 18 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [PiLp.sub_apply]
    rw [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
  have hpyth : ‖y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ ‖x‖ ^ 2 := by
    intro heq
    have hnorm : ‖x‖ ^ 2 = ‖(x - y) + y‖ ^ 2 := by rw [sub_add_cancel]
    rw [norm_add_sq_real, hinner] at hnorm
    linarith
  exact ⟨hinner, by rw [hinner]; norm_num, hpyth⟩

end Papers.arxiv_1512_08112
