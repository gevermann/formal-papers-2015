module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Tim Ophelders, Bettina
   Speckmann, "Computing the Similarity Between Moving Curves", arXiv:1507.03819v1,
   https://arxiv.org/abs/1507.03819v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03819.Hardness1D
public import Mathlib.Analysis.Normed.Lp.PiLp
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of 1.5-Approximation for Orientation-Preserving Surface Matching (`thm:fdOrient`)

This module formalizes Section 5.1 (`sec:orient`, `main.tex:693–730`) and Theorem 11
(`thm:fdOrient`, `main.tex:727–729`) of Buchin–Ophelders–Speckmann (`arXiv:1507.03819`):

* **`ℝ²` under the maximum (`L^∞`) norm** (`R2LInf := PiLp ⊤ (fun _ : Fin 2 => ℝ)`): standard
  2D `L^∞`-normed space (`‖mkR2 x y‖ = max |x| |y|`).
* **Second-coordinate clause-locking gadget** (`colA2`, `colB2`, `height2DA`, `height2DB`,
  `gridA2D`, `gridB2D`, `hardMesh2DA`, `hardMesh2DB`): pairs the 1D gadget of `HardnessGadget`
  with horizontal stripes separating each clause's three disjunct rows by red valleys (`3`) from
  `A`'s clause peak (`6`), locking the entire clause row `t_A = 4c + 2` into a single disjunct band
  `(6c + 2r, 6c + 2r + 2)` under any orientation-preserving homeomorphism of cost `< 3`.
* **Exact `≤ 2` vs `≥ 3` gap** (`lem_fdOrient_sat`, `lem_fdOrient_unsat`) and **Theorem
  `thm:fdOrient`** (`thm_fdOrient_npHard`, `thm_fdOrient`): unless `P = NP`, no polynomial-time
  algorithm can approximate `orientPreservingFrechetDist` between two quadrilateral meshes embedded
  in `ℝ²` under the maximum norm within a factor `1.5`.

## Main definitions

* `R2LInf`: `ℝ²` equipped with the maximum (`L^∞`) norm `PiLp ⊤ (fun _ : Fin 2 => ℝ)`.
* `MeshGrid2D`, `encMeshPair2D`, `gridToQuadMesh2D`: discrete 2D mesh pair encoding.
* `hardMesh2DA`, `hardMesh2DB`, `reduce2D`: 3-SAT 2D height-map reduction.
* `orientGap15`: factor-`1.5` (`≤ 2` vs `≥ 3`) gap promise problem for orientation-preserving
  surface Fréchet distance in `R2LInf`.

## Main results

* `lem_fdOrient_sat`, `lem_fdOrient_unsat`: `≤ 2` for satisfiable and `≥ 3` for unsatisfiable
  nonempty 3-CNF formulas.
* `computableInPolyTime_reduce2D`: polynomial-time computability of the 2D reduction.
* `thm_fdOrient_npHard`, `thm_fdOrient` (**Theorem `thm:fdOrient`**).

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 5.1 (`sec:orient`), Theorem 11 (`thm:fdOrient`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### `ℝ²` Under the Maximum (`L^∞`) Norm -/

/-- `ℝ²` equipped with the maximum (`L^∞`) norm (`main.tex:721, 728`). -/
abbrev R2LInf := PiLp ⊤ (fun _ : Fin 2 => ℝ)

/-- Construct a point `(x, y) ∈ R2LInf`. -/
def mkR2 (x y : ℝ) : R2LInf :=
  WithLp.toLp ⊤ (fun i : Fin 2 => if i = 0 then x else y)

theorem mkR2_coord0 (x y : ℝ) : (mkR2 x y).ofLp 0 = x := by rfl

theorem mkR2_coord1 (x y : ℝ) : (mkR2 x y).ofLp 1 = y := by rfl

/-- The norm on `R2LInf` is the maximum (`L^∞`) norm `max |x| |y|`. -/
theorem norm_mkR2 (x y : ℝ) : ‖mkR2 x y‖ = max |x| |y| := by
  rw [PiLp.norm_eq_ciSup]
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · simp [mkR2_coord0, Real.norm_eq_abs]
    · simp [mkR2_coord1, Real.norm_eq_abs]
  · refine max_le ?_ ?_
    · simpa [mkR2_coord0, Real.norm_eq_abs] using
        le_ciSup (f := fun i : Fin 2 => ‖(mkR2 x y).ofLp i‖) (Set.finite_range _).bddAbove 0
    · simpa [mkR2_coord1, Real.norm_eq_abs] using
        le_ciSup (f := fun i : Fin 2 => ‖(mkR2 x y).ofLp i‖) (Set.finite_range _).bddAbove 1

/-- Difference norm in `R2LInf` equals `max |u.0 - v.0| |u.1 - v.1|`. -/
theorem norm_sub_R2LInf (u v : R2LInf) :
    ‖u - v‖ = max |u.ofLp 0 - v.ofLp 0| |u.ofLp 1 - v.ofLp 1| := by
  have heq : u - v = mkR2 (u.ofLp 0 - v.ofLp 0) (u.ofLp 1 - v.ofLp 1) := by
    apply WithLp.ofLp_injective ⊤
    funext i; fin_cases i <;> rfl
  rw [heq, norm_mkR2]

/-- Projecting a `QuadMesh P T R2LInf` onto coordinate `idx : Fin 2`. -/
def quadMeshCoord {P T : ℕ} (M : QuadMesh P T R2LInf) (idx : Fin 2) : QuadMesh P T ℝ where
  vertex i k := (M.vertex i k).ofLp idx

/-- Evaluation of `QuadMesh P T R2LInf` commutes with coordinate projection. -/
theorem quadMesh_eval_ofLp {P T : ℕ} (M : QuadMesh P T R2LInf) (idx : Fin 2) (x t : ℝ) :
    (M.eval x t).ofLp idx = (quadMeshCoord M idx).eval x t := by
  -- Use `eval_eq_pwlEval_x` and linearity of `WithLp.ofLp` via `Finset.sum`
  have hpwl : ∀ {N : ℕ} (v : Fin (N + 1) → R2LInf) (z : ℝ),
      (pwlEval N v z).ofLp idx = pwlEval N (fun i => (v i).ofLp idx) z := by
    intro N v z
    -- `pwlEval` is a finite linear combination; check via the unit cell or `eval_affine`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h1 : pwlEval 0 v z = pwlEval 0 v ((0 : Fin 1) : ℝ) := by
        rw [pwlEval_clamp]; simp
      have h2 : pwlEval 0 (fun i => (v i).ofLp idx) z =
          pwlEval 0 (fun i => (v i).ofLp idx) ((0 : Fin 1) : ℝ) := by
        rw [pwlEval_clamp]; simp
      rw [h1, h2, pwlEval_grid 0 v 0, pwlEval_grid 0 _ 0]
    · set y := max 0 (min (N : ℝ) z)
      have hy : y ∈ Set.Icc (0 : ℝ) N :=
        ⟨le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_left _ _)⟩
      obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hN hy
      rw [pwlEval_clamp N v z, pwlEval_clamp N _ z, pwlEval_cell hk v hk0 hk1,
        pwlEval_cell hk _ hk0 hk1]
      rfl
  rw [M.eval_eq_pwlEval_x, (quadMeshCoord M idx).eval_eq_pwlEval_x, hpwl]
  congr 1; funext i; exact hpwl (fun j => M.vertex i j) t

/-! ### Discrete 2D Mesh Encoding and Factor-1.5 Gap Promise Problem -/

/-- A discrete 2D quadrilateral mesh encoded as a column-major table of integer `(x, y)` pairs. -/
abbrev MeshGrid2D := List (List (ℕ × ℕ))

/-- Standard binary framed-list encoding for pairs of discrete 2D quadrilateral meshes. -/
def encMeshPair2D : (MeshGrid2D × MeshGrid2D) ↪ List Bool :=
  encPair (encList (encList (encPair encNat encNat))) (encList (encList (encPair encNat encNat)))

/-- Interpret a discrete `MeshGrid2D` as a `QuadMesh` in `R2LInf`. -/
def gridToQuadMesh2D (G : MeshGrid2D) :
    QuadMesh (G.length - 1) ((G.headD []).length - 1) R2LInf where
  vertex i k :=
    let pt := (G.getD i.1 []).getD k.1 (0, 0)
    mkR2 (pt.1 : ℝ) (pt.2 : ℝ)

/-- Orientation-preserving Fréchet distance of a pair of discrete 2D meshes under `L^∞`. -/
noncomputable def meshPairOrientDist (p : MeshGrid2D × MeshGrid2D) : ℝ :=
  orientPreservingFrechetDist (gridToQuadMesh2D p.1) (gridToQuadMesh2D p.2)

/-- Factor-`1.5` (`≤ 2` vs `≥ 3`) gap promise problem for orientation-preserving Fréchet distance
of 2D quadrilateral meshes under the maximum norm (`thm:fdOrient`). -/
noncomputable def orientGap15 : PromiseProblem (MeshGrid2D × MeshGrid2D) :=
  PromiseProblem.gapMin meshPairOrientDist (fun _ => 2) (fun _ => 3)

/-! ### Second-Coordinate Gadget (`fig:terrainsNPC2`) and 2D Reduction -/

/-- Second-coordinate column for mesh `A`: `0` at `4c`, `5` at `4c+1, 4c+3`, `6` at `4c+2`. -/
def colA2 (m : ℕ) : List ℕ :=
  0 :: (List.range m).flatMap fun _ => [5, 6, 5, 0]

/-- Second-coordinate column for mesh `B`: `0` at `6c`, `3` at `6c+2, 6c+4`, `5` at odd rows. -/
def colB2 (m : ℕ) : List ℕ :=
  0 :: (List.range m).flatMap fun _ => [5, 3, 5, 3, 5, 0]

/-- Exact second coordinate of mesh `A` at time `t`. -/
def height2DA (t : ℕ) : ℕ :=
  match t % 4 with
  | 0 => 0
  | 2 => 6
  | _ => 5

/-- Exact second coordinate of mesh `B` at time `t`. -/
def height2DB (t : ℕ) : ℕ :=
  match t % 6 with
  | 0 => 0
  | 2 => 3
  | 4 => 3
  | _ => 5

/-- Discrete 2D grid for mesh `A` of a 3-CNF formula `φ`. -/
def gridA2D (φ : CNF ℕ) : MeshGrid2D :=
  (gridA1D φ).map fun col => col.zip (colA2 φ.length)

/-- Discrete 2D grid for mesh `B` of a 3-CNF formula `φ`. -/
def gridB2D (φ : CNF ℕ) : MeshGrid2D :=
  (gridB1D φ).map fun col => col.zip (colB2 φ.length)

/-- Trivial 2D YES gadget (distance `0 ≤ 2`). -/
def satGadget2D : MeshGrid2D × MeshGrid2D :=
  ([[(0, 0), (0, 0)], [(0, 0), (0, 0)]], [[(0, 0), (0, 0)], [(0, 0), (0, 0)]])

/-- Trivial 2D NO gadget (distance `3 ≥ 3`). -/
def unsatGadget2D : MeshGrid2D × MeshGrid2D :=
  ([[(0, 0), (0, 0)], [(0, 0), (0, 0)]], [[(3, 0), (3, 0)], [(3, 0), (3, 0)]])

/-- Polynomial-time reduction from `ExactThreeSAT` to 2D orientation-preserving surface matching. -/
def reduce2D (φ : CNF ℕ) : MeshGrid2D × MeshGrid2D :=
  if !(φ.all fun c => c.length == 3) then unsatGadget2D
  else if φ.isEmpty then satGadget2D
  else (gridA2D φ, gridB2D φ)

/-- Typed `(4n + 1) × (4m)` 2D gadget mesh `A` in `R2LInf`. -/
def hardMesh2DA (φ : CNF ℕ) : QuadMesh (4 * φ.distinctVars.length + 1) (4 * φ.length) R2LInf where
  vertex p t := mkR2 (height1DA p.1 t.1 : ℝ) (height2DA t.1 : ℝ)

/-- Typed `(4n + 1) × (6m)` 2D gadget mesh `B` in `R2LInf`. -/
def hardMesh2DB (φ : CNF ℕ) : QuadMesh (4 * φ.distinctVars.length + 1) (6 * φ.length) R2LInf where
  vertex q t := mkR2 (height1DB φ q.1 t.1 : ℝ) (height2DB t.1 : ℝ)

/-- Second-coordinate scalar mesh of `hardMesh2DA φ`. -/
def hardMesh2DA_c1 (φ : CNF ℕ) : QuadMesh (4 * φ.distinctVars.length + 1) (4 * φ.length) ℝ where
  vertex _ t := (height2DA t.1 : ℝ)

/-- Second-coordinate scalar mesh of `hardMesh2DB φ`. -/
def hardMesh2DB_c1 (φ : CNF ℕ) : QuadMesh (4 * φ.distinctVars.length + 1) (6 * φ.length) ℝ where
  vertex _ t := (height2DB t.1 : ℝ)

theorem quadMeshCoord_hardMesh2DA_0 (φ : CNF ℕ) :
    quadMeshCoord (hardMesh2DA φ) 0 = hardMesh1DA φ :=
  QuadMesh.ext (funext fun i => funext fun k => (hardMesh1DA_vertex φ i k).symm)

theorem quadMeshCoord_hardMesh2DB_0 (φ : CNF ℕ) :
    quadMeshCoord (hardMesh2DB φ) 0 = hardMesh1DB φ :=
  QuadMesh.ext (funext fun j => funext fun l => (hardMesh1DB_vertex φ j l).symm)

theorem quadMeshCoord_hardMesh2DA_1 (φ : CNF ℕ) :
    quadMeshCoord (hardMesh2DA φ) 1 = hardMesh2DA_c1 φ := by rfl

theorem quadMeshCoord_hardMesh2DB_1 (φ : CNF ℕ) :
    quadMeshCoord (hardMesh2DB φ) 1 = hardMesh2DB_c1 φ := by rfl

/-! ### Grid-to-Typed-Mesh Equivalence for `gridA2D` / `gridB2D` -/

private theorem length_flatMap_const2 {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ L, (f x).length = k) : (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a List.mem_cons_self, ih fun x hx => hk x (List.mem_cons_of_mem a hx)]
    ring

private theorem getD_flatMap_const2 {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hk : 0 < k) (hlen : ∀ x ∈ L, (f x).length = k) (d : β) (idx : ℕ)
    (hidx : idx < L.length * k) :
    (L.flatMap f).getD idx d = (f (L[idx / k]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))).getD
      (idx % k) d := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_cons] at hidx ⊢
    have ha_len : (f a).length = k := hlen a List.mem_cons_self
    by_cases hlt : idx < k
    · have hdiv : idx / k = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % k = idx := Nat.mod_eq_of_lt hlt
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : idx < (f a).length), hdiv, hmod,
        List.getElem_cons_zero]
    · have hge : k ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - k < as.length * k := by
        have : (as.length + 1) * k = as.length * k + k := by ring
        omega
      have hidx_eq : idx = k + (idx - k) := by omega
      have hdiv_add : idx / k = (idx - k) / k + 1 := by
        conv_lhs => rw [hidx_eq]
        rw [Nat.add_div_left _ hk]
      have hmod_sub : (idx - k) % k = idx % k := by
        conv_rhs => rw [hidx_eq]
        rw [Nat.add_mod_left]
      have happ : (f a ++ as.flatMap f).getD idx d = (as.flatMap f).getD (idx - k) d := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (f a).length ≤ idx), ha_len]
      rw [happ, ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) (idx - k) hsub]
      have hcons : (a :: as)[idx / k]'(Nat.div_lt_of_lt_mul
          (by rwa [Nat.mul_comm] : idx < k * (as.length + 1))) =
          as[(idx - k) / k]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) := by
        simp only [hdiv_add, List.getElem_cons_succ]
      rw [hcons, hmod_sub]

private theorem colA2_length (m : ℕ) : (colA2 m).length = 4 * m + 1 := by
  unfold colA2
  rw [List.length_cons, length_flatMap_const2 _ _ 4 (fun _ _ => rfl), List.length_range]; ring

private theorem colB2_length (m : ℕ) : (colB2 m).length = 6 * m + 1 := by
  unfold colB2
  rw [List.length_cons, length_flatMap_const2 _ _ 6 (fun _ _ => rfl), List.length_range]; ring

private theorem colA2_getD (m t : ℕ) (ht : t ≤ 4 * m) :
    (colA2 m).getD t 0 = height2DA t := by
  cases t with
  | zero => simp [colA2, height2DA]
  | succ t' =>
    simp only [colA2, List.getD_cons_succ]
    rw [getD_flatMap_const2 (List.range m) _ 4 (by omega) (fun _ _ => rfl) 0 t'
      (by rw [List.length_range]; omega)]
    have hm : t' % 4 < 4 := Nat.mod_lt t' (by omega)
    interval_cases h : t' % 4 <;>
      simp [height2DA, show (t' + 1) % 4 = (t' % 4 + 1) % 4 by omega, h]

private theorem colB2_getD (m t : ℕ) (ht : t ≤ 6 * m) :
    (colB2 m).getD t 0 = height2DB t := by
  cases t with
  | zero => simp [colB2, height2DB]
  | succ t' =>
    simp only [colB2, List.getD_cons_succ]
    rw [getD_flatMap_const2 (List.range m) _ 6 (by omega) (fun _ _ => rfl) 0 t'
      (by rw [List.length_range]; omega)]
    have hm : t' % 6 < 6 := Nat.mod_lt t' (by omega)
    interval_cases h : t' % 6 <;>
      simp [height2DB, show (t' + 1) % 6 = (t' % 6 + 1) % 6 by omega, h]

private theorem orientPreservingFrechetDist_congr_dim {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {P₁ P₂ Q₁ Q₂ T₁ T₁' T₂ T₂' : ℕ}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hT₁ : T₁ = T₁') (hT₂ : T₂ = T₂')
    (A₁ : QuadMesh P₁ T₁ E) (A₂ : QuadMesh P₂ T₁' E)
    (B₁ : QuadMesh Q₁ T₂ E) (B₂ : QuadMesh Q₂ T₂' E)
    (hA : ∀ (i : Fin (P₁ + 1)) (k : Fin (T₁ + 1)),
      A₁.vertex i k = A₂.vertex ⟨i.1, by omega⟩ ⟨k.1, by omega⟩)
    (hB : ∀ (j : Fin (Q₁ + 1)) (l : Fin (T₂ + 1)),
      B₁.vertex j l = B₂.vertex ⟨j.1, by omega⟩ ⟨l.1, by omega⟩) :
    orientPreservingFrechetDist A₁ B₁ = orientPreservingFrechetDist A₂ B₂ := by
  subst hP; subst hQ; subst hT₁; subst hT₂
  have hAe : A₁ = A₂ := QuadMesh.ext (funext fun i => funext fun k => hA i k)
  have hBe : B₁ = B₂ := QuadMesh.ext (funext fun j => funext fun l => hB j l)
  rw [hAe, hBe]

theorem meshPairOrientDist_grid2D (φ : CNF ℕ) :
    meshPairOrientDist (gridA2D φ, gridB2D φ) =
      orientPreservingFrechetDist (hardMesh2DA φ) (hardMesh2DB φ) := by
  have hlenA : (gridA2D φ).length = 4 * φ.distinctVars.length + 2 := by
    unfold gridA2D; rw [List.length_map, gridA1D_length]
  have hlenB : (gridB2D φ).length = 4 * φ.distinctVars.length + 2 := by
    unfold gridB2D; rw [List.length_map, gridB1D_length]
  have hheadA : ((gridA2D φ).headD []).length = 4 * φ.length + 1 := by
    unfold gridA2D
    obtain ⟨c0, cs, hcs⟩ := List.exists_cons_of_ne_nil (gridA1D_ne_nil φ)
    have hc0 : c0.length = 4 * φ.length + 1 := by
      have := gridA1D_head_length φ; rwa [hcs, List.headD_cons] at this
    rw [hcs, List.map_cons, List.headD_cons, List.length_zip, hc0, colA2_length, min_self]
  have hheadB : ((gridB2D φ).headD []).length = 6 * φ.length + 1 := by
    unfold gridB2D
    obtain ⟨c0, cs, hcs⟩ := List.exists_cons_of_ne_nil (gridB1D_ne_nil φ)
    have hc0 : c0.length = 6 * φ.length + 1 := by
      have := gridB1D_head_length φ; rwa [hcs, List.headD_cons] at this
    rw [hcs, List.map_cons, List.headD_cons, List.length_zip, hc0, colB2_length, min_self]
  unfold meshPairOrientDist; dsimp only
  refine orientPreservingFrechetDist_congr_dim
    (by omega) (by omega) (by omega) (by omega) _ _ _ _ ?_ ?_
  · intro i k
    have hi : i.1 < (gridA1D φ).length := by
      have hi' := i.2; rw [gridA1D_length]; omega
    have hk : k.1 < 4 * φ.length + 1 := by
      have hk' := k.2; omega
    have hcol_len : ((gridA1D φ)[i.1]'hi).length = 4 * φ.length + 1 :=
      gridA1D_col_length φ _ (List.getElem_mem hi)
    have h1 : (gridA2D φ).getD i.1 [] = ((gridA1D φ).getD i.1 []).zip (colA2 φ.length) := by
      unfold gridA2D
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    have hzip : (((gridA1D φ).getD i.1 []).zip (colA2 φ.length)).getD k.1 (0, 0) =
        (((gridA1D φ).getD i.1 []).getD k.1 0, (colA2 φ.length).getD k.1 0) := by
      have hlen1 : ((gridA1D φ).getD i.1 []).length = 4 * φ.length + 1 := by
        simpa [List.getD_eq_getElem?_getD, hi] using hcol_len
      have hlen2 : (colA2 φ.length).length = 4 * φ.length + 1 := colA2_length φ.length
      have hlenz : (((gridA1D φ).getD i.1 []).zip (colA2 φ.length)).length = 4 * φ.length + 1 := by
        rw [List.length_zip, hlen1, hlen2, min_self]
      have hkz : k.1 < (((gridA1D φ).getD i.1 []).zip (colA2 φ.length)).length := by omega
      have hk1 : k.1 < ((gridA1D φ).getD i.1 []).length := by omega
      have hk2 : k.1 < (colA2 φ.length).length := by omega
      simp only [List.getD_eq_getElem?_getD] at hkz hk1 ⊢
      rw [List.getElem?_eq_getElem hkz, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
      simp only [Option.getD_some, List.getElem_zip]
    simp only [gridToQuadMesh2D, hardMesh2DA, h1, hzip]
    rw [gridA1D_getD φ i.1 k.1 (by rw [gridA1D_length] at hi; omega) (by omega),
      colA2_getD φ.length k.1 (by omega)]
  · intro j l
    have hj : j.1 < (gridB1D φ).length := by
      have hj' := j.2; rw [gridB1D_length]; omega
    have hl : l.1 < 6 * φ.length + 1 := by
      have hl' := l.2; omega
    have hcol_len : ((gridB1D φ)[j.1]'hj).length = 6 * φ.length + 1 :=
      gridB1D_col_length φ _ (List.getElem_mem hj)
    have h1 : (gridB2D φ).getD j.1 [] = ((gridB1D φ).getD j.1 []).zip (colB2 φ.length) := by
      unfold gridB2D
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    have hzip : (((gridB1D φ).getD j.1 []).zip (colB2 φ.length)).getD l.1 (0, 0) =
        (((gridB1D φ).getD j.1 []).getD l.1 0, (colB2 φ.length).getD l.1 0) := by
      have hlen1 : ((gridB1D φ).getD j.1 []).length = 6 * φ.length + 1 := by
        simpa [List.getD_eq_getElem?_getD, hj] using hcol_len
      have hlen2 : (colB2 φ.length).length = 6 * φ.length + 1 := colB2_length φ.length
      have hlenz : (((gridB1D φ).getD j.1 []).zip (colB2 φ.length)).length = 6 * φ.length + 1 := by
        rw [List.length_zip, hlen1, hlen2, min_self]
      have hlz : l.1 < (((gridB1D φ).getD j.1 []).zip (colB2 φ.length)).length := by omega
      have hl1 : l.1 < ((gridB1D φ).getD j.1 []).length := by omega
      have hl2 : l.1 < (colB2 φ.length).length := by omega
      simp only [List.getD_eq_getElem?_getD] at hlz hl1 ⊢
      rw [List.getElem?_eq_getElem hlz, List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
      simp only [Option.getD_some, List.getElem_zip]
    simp only [gridToQuadMesh2D, hardMesh2DB, h1, hzip]
    rw [gridB1D_getD φ j.1 l.1 (by rw [gridB1D_length] at hj; omega) (by omega),
      colB2_getD φ.length l.1 (by omega)]

/-! ### Second-Coordinate Clause Band Locking (NO Direction) -/

/-- The second-coordinate scalar mesh is independent of position `x`. -/
private theorem eval_hardMesh2DA_c1_indep (φ : CNF ℕ) (x : ℝ) (t : Fin (4 * φ.length + 1)) :
    (hardMesh2DA_c1 φ).eval x (t : ℝ) = (height2DA t.1 : ℝ) := by
  rw [(hardMesh2DA_c1 φ).eval_eq_pwlEval_x]
  have hrow : ∀ i : Fin (4 * φ.distinctVars.length + 1 + 1),
      pwlEval (4 * φ.length) (fun j => (hardMesh2DA_c1 φ).vertex i j) (t : ℝ) =
        (height2DA t.1 : ℝ) := fun i => by
    rw [pwlEval_grid]; rfl
  simp_rw [hrow]
  have hconst : ∀ (N : ℕ) (c : ℝ) (z : ℝ), pwlEval N (fun _ => c) z = c := by
    intro N c z
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [pwlEval_clamp]
      have h0 : max (0 : ℝ) (min (0 : ℝ) z) = ((0 : Fin 1) : ℝ) := by simp
      simp only [Nat.cast_zero, h0, pwlEval_grid]
    · set y := max 0 (min (N : ℝ) z)
      have hy : y ∈ Set.Icc (0 : ℝ) N :=
        ⟨le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_left _ _)⟩
      obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hN hy
      rw [pwlEval_clamp N _ z, pwlEval_cell hk _ hk0 hk1]
      simp only [smul_eq_mul]; ring
  exact hconst _ _ x

/-- The 2nd-coordinate scalar mesh of `B` equals `pwlEval (6m) height2DB t`, independent of `q`. -/
private theorem eval_hardMesh2DB_c1_eq (φ : CNF ℕ) (q t : ℝ) :
    (hardMesh2DB_c1 φ).eval q t =
      pwlEval (6 * φ.length) (fun k : Fin (6 * φ.length + 1) => (height2DB k.1 : ℝ)) t := by
  rw [(hardMesh2DB_c1 φ).eval_eq_pwlEval_x]
  have hconst : ∀ (N : ℕ) (c : ℝ) (z : ℝ), pwlEval N (fun _ => c) z = c := by
    intro N c z
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [pwlEval_clamp]
      have h0 : max (0 : ℝ) (min (0 : ℝ) z) = ((0 : Fin 1) : ℝ) := by simp
      simp only [Nat.cast_zero, h0, pwlEval_grid]
    · set y := max 0 (min (N : ℝ) z)
      have hy : y ∈ Set.Icc (0 : ℝ) N :=
        ⟨le_max_left _ _, max_le (Nat.cast_nonneg N) (min_le_left _ _)⟩
      obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hN hy
      rw [pwlEval_clamp N _ z, pwlEval_cell hk _ hk0 hk1]
      simp only [smul_eq_mul]; ring
  have hv : ∀ i, pwlEval (6 * φ.length) (fun j => (hardMesh2DB_c1 φ).vertex i j) t =
      pwlEval (6 * φ.length) (fun k : Fin (6 * φ.length + 1) => (height2DB k.1 : ℝ)) t :=
    fun _ => rfl
  simp_rw [hv]
  exact hconst _ _ q

/-- Properties of the 1D 2nd-coordinate curve `g(t) = pwlEval (6m) height2DB t`:
1. `g(t) ≤ 3` at every even integer `t = 2r` (`g(6c) = 0`, `g(6c+2) = g(6c+4) = 3`).
2. `g(t) < 3` is covered by the `m + 1` disjoint intervals `(6c - 1, 6c + 1)`, with `g` decreasing
   on `[6c - 1, 6c]` and increasing on `[6c, 6c + 1]`. -/
private theorem hardMesh2DB_c1_sublevel_three (m : ℕ) (hm : 0 < m) :
    let g : ℝ → ℝ := pwlEval (6 * m) (fun k : Fin (6 * m + 1) => (height2DB k.1 : ℝ))
    (∀ t ∈ Set.Icc (0 : ℝ) (6 * m : ℕ), g t < 3 →
      ∃ c : Fin (m + 1), t ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1)) ∧
    (∀ (c : Fin (m + 1)) (x y z : ℝ),
      x ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      y ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      g x < 3 → g y < 3 → x ≤ z → z ≤ y → g z < 3) ∧
    (∀ (c : Fin (m + 1)) (x z : ℝ),
      x ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      g x < 3 → x < z → 3 ≤ g z → (6 * c.1 : ℝ) < z) ∧
    (∀ (c : Fin (m + 1)) (y z : ℝ),
      y ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      g y < 3 → z < y → 3 ≤ g z → z < (6 * c.1 : ℝ)) ∧
    (∀ k : Fin (6 * m + 1), k.1 % 2 = 0 → g (k : ℝ) ≤ 3) := by
  intro g
  have hm6 : 0 < 6 * m := by omega
  have hleft_dec : ∀ (c : Fin (m + 1)) {x z : ℝ},
      (6 * c.1 : ℝ) - 1 ≤ x → x ≤ z → z ≤ (6 * c.1 : ℝ) → g z ≤ g x := by
    intro c x z hx hxz hz
    by_cases hc : 0 < c.1
    · have hk : 6 * c.1 - 1 < 6 * m := by omega
      have hcast : ((6 * c.1 - 1 : ℕ) : ℝ) = (6 * c.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hcast1 : ((6 * c.1 - 1 : ℕ) : ℝ) + 1 = (6 * c.1 : ℝ) := by linarith
      dsimp only [g]
      rw [pwlEval_cell hk _ (by linarith) (by linarith),
        pwlEval_cell hk _ (by linarith) (by linarith)]
      have hm1 : (6 * c.1 - 1) % 6 = 5 := by omega
      have hm2 : (6 * c.1 - 1 + 1) % 6 = 0 := by omega
      simp only [height2DB, hm1, hm2, smul_eq_mul, Nat.cast_ofNat, Nat.cast_zero]; nlinarith
    · have hc0 : c.1 = 0 := by omega
      have hclamp : ∀ w : ℝ, w ≤ 0 → g w = 0 := by
        intro w hw; dsimp only [g]; rw [pwlEval_clamp]
        have hmin : min ((6 * m : ℕ) : ℝ) w = w := min_eq_right (hw.trans (Nat.cast_nonneg _))
        have hmax : max (0 : ℝ) w = 0 := max_eq_left hw
        rw [hmin, hmax, show (0 : ℝ) = ((0 : Fin (6 * m + 1)) : ℝ) from by simp, pwlEval_grid]
        simp [height2DB]
      rw [hc0] at hz; simp only [Nat.cast_zero, mul_zero] at hz
      rw [hclamp z hz, hclamp x (hxz.trans hz)]
  have hright_inc : ∀ (c : Fin (m + 1)) {z y : ℝ},
      (6 * c.1 : ℝ) ≤ z → z ≤ y → y ≤ (6 * c.1 : ℝ) + 1 → g z ≤ g y := by
    intro c z y hz hzy hy
    by_cases hc : c.1 < m
    · have hk : 6 * c.1 < 6 * m := by omega
      have hcast : ((6 * c.1 : ℕ) : ℝ) = (6 * c.1 : ℝ) := by push_cast; rfl
      dsimp only [g]
      rw [pwlEval_cell hk _ (by linarith) (by linarith),
        pwlEval_cell hk _ (by linarith) (by linarith)]
      have hm1 : (6 * c.1) % 6 = 0 := by omega
      have hm2 : (6 * c.1 + 1) % 6 = 1 := by omega
      simp only [height2DB, hm1, hm2, smul_eq_mul, Nat.cast_ofNat, Nat.cast_zero]; nlinarith
    · have hcm : c.1 = m := by omega
      have hclamp : ∀ w : ℝ, ((6 * m : ℕ) : ℝ) ≤ w → g w = 0 := by
        intro w hw; dsimp only [g]; rw [pwlEval_clamp]
        have hmin : min ((6 * m : ℕ) : ℝ) w = ((6 * m : ℕ) : ℝ) := min_eq_left hw
        have hmax : max (0 : ℝ) ((6 * m : ℕ) : ℝ) = ((6 * m : ℕ) : ℝ) :=
          max_eq_right (Nat.cast_nonneg _)
        rw [hmin, hmax, show ((6 * m : ℕ) : ℝ) = ((⟨6 * m, Nat.lt_succ_self _⟩ :
          Fin (6 * m + 1)) : ℝ) from rfl, pwlEval_grid]
        simp [height2DB, show (6 * m) % 6 = 0 by omega]
      have hzm : ((6 * m : ℕ) : ℝ) ≤ z := by push_cast [← hcm]; exact hz
      rw [hclamp z hzm, hclamp y (hzm.trans hzy)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht hlt
    obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hm6 ht
    dsimp only [g] at hlt
    rw [pwlEval_cell hk _ hk0 hk1] at hlt
    simp only [smul_eq_mul] at hlt
    have hm6k : k % 6 < 6 := Nat.mod_lt k (by omega)
    interval_cases hmod : k % 6
    · let c : Fin (m + 1) := ⟨k / 6, by omega⟩
      have hkeq : (k : ℝ) = (6 * c.1 : ℝ) := by
        have : k = 6 * c.1 := by dsimp only [c]; omega
        exact_mod_cast this
      have hm1 : (k + 1) % 6 = 1 := by omega
      simp only [height2DB, hmod, hm1, Nat.cast_ofNat, Nat.cast_zero] at hlt
      exact ⟨c, by linarith, by linarith⟩
    · exfalso
      have hm1 : (k + 1) % 6 = 2 := by omega
      simp only [height2DB, hmod, hm1, Nat.cast_ofNat] at hlt; nlinarith
    · exfalso
      have hm1 : (k + 1) % 6 = 3 := by omega
      simp only [height2DB, hmod, hm1, Nat.cast_ofNat] at hlt; nlinarith
    · exfalso
      have hm1 : (k + 1) % 6 = 4 := by omega
      simp only [height2DB, hmod, hm1, Nat.cast_ofNat] at hlt; nlinarith
    · exfalso
      have hm1 : (k + 1) % 6 = 5 := by omega
      simp only [height2DB, hmod, hm1, Nat.cast_ofNat] at hlt; nlinarith
    · let c : Fin (m + 1) := ⟨k / 6 + 1, by omega⟩
      have hkeq : (k : ℝ) + 1 = (6 * c.1 : ℝ) := by
        have : k + 1 = 6 * c.1 := by dsimp only [c]; omega
        have : ((k + 1 : ℕ) : ℝ) = (6 * c.1 : ℝ) := by exact_mod_cast this
        push_cast at this; exact this
      have hm1 : (k + 1) % 6 = 0 := by omega
      simp only [height2DB, hmod, hm1, Nat.cast_ofNat, Nat.cast_zero] at hlt
      exact ⟨c, by linarith, by linarith⟩
  · intro c x y z hx hy hBx hBy hxz hzy
    by_cases hz : z ≤ (6 * c.1 : ℝ)
    · exact (hleft_dec c hx.1.le hxz hz).trans_lt hBx
    · exact (hright_inc c (le_of_not_ge hz) hzy hy.2.le).trans_lt hBy
  · intro c x z hx hBx hxz hBz
    by_contra hle; push Not at hle
    linarith [hleft_dec c hx.1.le hxz.le hle]
  · intro c y z hy hBy hzy hBz
    by_contra hle; push Not at hle
    linarith [hright_inc c hle hzy.le hy.2.le]
  · intro k hk2
    dsimp only [g]; rw [pwlEval_grid]
    unfold height2DB
    have h6 : k.1 % 6 = 0 ∨ k.1 % 6 = 2 ∨ k.1 % 6 = 4 := by omega
    rcases h6 with h | h | h <;> simp [h]

/-- **2D NO direction**: If a nonempty 3-CNF formula `φ` is unsatisfiable, then
`3 ≤ orientPreservingFrechetDist (hardMesh2DA φ) (hardMesh2DB φ)`. -/
theorem lem_fdOrient_unsat (φ : CNF ℕ) (hne : φ ≠ []) (h3 : ∀ c ∈ φ, c.length = 3)
    (hunsat : ¬φ.Satisfiable) :
    3 ≤ orientPreservingFrechetDist (hardMesh2DA φ) (hardMesh2DB φ) := by
  let n := φ.distinctVars.length
  let m := φ.length
  have hm : 0 < m := List.length_pos_iff.mpr hne
  have hneM : Nonempty (OrientPreservingMatching (4 * n + 1) (4 * n + 1) (4 * m) (6 * m)) :=
    ⟨OrientPreservingMatching.ofAsyncDyn (AsyncDynMatching.ofAsyncConst
      ⟨MonoHomeomorph.refl _, MonoHomeomorph.linear (by omega) (by omega)⟩)⟩
  refine le_orientPreservingFrechetDist hneM (hardMesh2DA φ) (hardMesh2DB φ) fun μ => ?_
  by_contra hlt; push Not at hlt
  have hpt : ∀ (p : ParamIcc (4 * n + 1)) (t : ParamIcc (4 * m)),
      |(hardMesh1DA φ).eval p.1 t.1 -
        (hardMesh1DB φ).eval (μ.toHomeomorph (p, t)).1.1 (μ.toHomeomorph (p, t)).2.1| < 3 ∧
      |(hardMesh2DA_c1 φ).eval p.1 t.1 -
        (hardMesh2DB_c1 φ).eval (μ.toHomeomorph (p, t)).1.1 (μ.toHomeomorph (p, t)).2.1| < 3 := by
    intro p t
    have hle := lt_of_le_of_lt
      (norm_sub_le_matchingCost (hardMesh2DA φ) (hardMesh2DB φ) μ.toHomeomorph.continuous (p, t))
      hlt
    rw [norm_sub_R2LInf, quadMesh_eval_ofLp, quadMesh_eval_ofLp, quadMesh_eval_ofLp,
      quadMesh_eval_ofLp, quadMeshCoord_hardMesh2DA_0, quadMeshCoord_hardMesh2DB_0,
      quadMeshCoord_hardMesh2DA_1, quadMeshCoord_hardMesh2DB_1] at hle
    exact max_lt_iff.mp hle
  -- Step 1: 1st-coordinate band lock gives global assignment `σ : ℕ → Bool`!
  obtain ⟨σ, hσ⟩ := orient_var_band_lock φ hne μ fun p t => (hpt p t).1
  -- Step 2: 2nd-coordinate left-edge (`p = 0`) interleaving locks `μ₂(0, 4c+2) ∈ (6c, 6c+6)`!
  obtain ⟨hcov2, hord2, hleft2, hright2, heven2⟩ := hardMesh2DB_c1_sublevel_three m hm
  let g := pwlEval (6 * m) (fun k : Fin (6 * m + 1) => (height2DB k.1 : ℝ))
  let tBase : Fin (m + 1) → ParamIcc (4 * m) := fun c =>
    ⟨((4 * c.1 : ℕ) : ℝ), Nat.cast_nonneg _, by exact_mod_cast (show 4 * c.1 ≤ 4 * m by omega)⟩
  let tPeak : Fin m → ParamIcc (4 * m) := fun c =>
    ⟨((4 * c.1 + 2 : ℕ) : ℝ), Nat.cast_nonneg _,
      by exact_mod_cast (show 4 * c.1 + 2 ≤ 4 * m by omega)⟩
  let aT : Fin (m + 1) → ℝ := fun c => (μ.toHomeomorph (paramZero (4 * n + 1), tBase c)).2.1
  let bT : Fin m → ℝ := fun c => (μ.toHomeomorph (paramZero (4 * n + 1), tPeak c)).2.1
  have hgaT : ∀ c : Fin (m + 1), g (aT c) < 3 := fun c => by
    have h := (hpt (paramZero (4 * n + 1)) (tBase c)).2
    have hA0 : (hardMesh2DA_c1 φ).eval (paramZero (4 * n + 1)).1 (tBase c).1 = 0 := by
      have := eval_hardMesh2DA_c1_indep φ (paramZero (4 * n + 1)).1 ⟨4 * c.1, by omega⟩
      simpa [tBase, height2DA, Nat.mul_mod_right] using this
    rw [hA0, eval_hardMesh2DB_c1_eq] at h
    linarith [(abs_lt.mp h).1]
  have hgbT : ∀ c : Fin m, 3 < g (bT c) := fun c => by
    have h := (hpt (paramZero (4 * n + 1)) (tPeak c)).2
    have hA6 : (hardMesh2DA_c1 φ).eval (paramZero (4 * n + 1)).1 (tPeak c).1 = 6 := by
      have := eval_hardMesh2DA_c1_indep φ (paramZero (4 * n + 1)).1 ⟨4 * c.1 + 2, by omega⟩
      have hm4 : (4 * c.1 + 2) % 4 = 2 := by omega
      simpa [tPeak, height2DA, hm4] using this
    rw [hA6, eval_hardMesh2DB_c1_eq] at h
    linarith [(abs_lt.mp h).2]
  have habT : ∀ c : Fin m, aT c.castSucc < bT c ∧ bT c < aT c.succ := fun c =>
    ⟨μ.strictMono_left (show (tBase c.castSucc).1 < (tPeak c).1 by
        dsimp only [tBase, tPeak, Fin.val_castSucc]
        exact_mod_cast (show 4 * c.1 < 4 * c.1 + 2 by omega)),
     μ.strictMono_left (show (tPeak c).1 < (tBase c.succ).1 by
        dsimp only [tBase, tPeak, Fin.val_succ]
        exact_mod_cast (show 4 * c.1 + 2 < 4 * (c.1 + 1) by omega))⟩
  have hsepT : ∀ c₁ c₂ : Fin (m + 1), c₁ < c₂ →
      ∀ x ∈ Set.Ioo ((6 * c₁.1 : ℝ) - 1) ((6 * c₁.1 : ℝ) + 1),
      ∀ y ∈ Set.Ioo ((6 * c₂.1 : ℝ) - 1) ((6 * c₂.1 : ℝ) + 1), x < y := by
    intro c₁ c₂ hc x hx y hy
    have hle : (6 * c₁.1 : ℝ) + 1 ≤ (6 * c₂.1 : ℝ) - 1 := by
      have : (c₁.1 : ℝ) + 1 ≤ (c₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hc
      linarith
    linarith [hx.2, hy.1]
  have haT_in := interleave_blocks hcov2 hsepT hord2
    (fun c => (μ.toHomeomorph (paramZero (4 * n + 1), tBase c)).2.2)
    hgaT (fun c => (hgbT c).le) habT
  -- Step 3: Derive `φ.eval σ = true`, contradicting `hunsat`!
  apply hunsat
  refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun cl hcl => ?_⟩
  obtain ⟨cIdx, hcIdx, rfl⟩ := List.getElem_of_mem hcl
  let cf : Fin m := ⟨cIdx, hcIdx⟩
  have hb_lo : (6 * cIdx : ℝ) < bT cf :=
    hleft2 cf.castSucc (aT cf.castSucc) (bT cf) (haT_in cf.castSucc) (hgaT cf.castSucc)
      (habT cf).1 (hgbT cf).le
  have hb_hi : bT cf < (6 * (cIdx + 1) : ℝ) := by
    have h := hright2 cf.succ (aT cf.succ) (bT cf) (haT_in cf.succ) (hgaT cf.succ)
      (habT cf).2 (hgbT cf).le
    simpa [cf, Fin.val_succ] using h
  -- Along the entire horizontal clause row `t = 4c + 2`, `μ₂(p, 4c+2)` never hits any even integer!
  have hne_even : ∀ (p : ParamIcc (4 * n + 1)) (k : Fin (6 * m + 1)), k.1 % 2 = 0 →
      (μ.toHomeomorph (p, tPeak cf)).2.1 ≠ (k : ℝ) := by
    intro p k hk2 heq
    have h := (hpt p (tPeak cf)).2
    have hA6 : (hardMesh2DA_c1 φ).eval p.1 (tPeak cf).1 = 6 := by
      have := eval_hardMesh2DA_c1_indep φ p.1 ⟨4 * cIdx + 2, by omega⟩
      have hm4 : (4 * cIdx + 2) % 4 = 2 := by omega
      simpa [tPeak, cf, height2DA, hm4] using this
    rw [hA6, eval_hardMesh2DB_c1_eq, heq] at h
    have hgle := heven2 k hk2
    linarith [(abs_lt.mp h).2]
  -- Pick the unique disjunct `r ∈ {0, 1, 2}` such that `bT cf ∈ (6c + 2r, 6c + 2r + 2)`!
  have hr_ex : ∃ r : ℕ, r < 3 ∧
      bT cf ∈ Set.Ioo ((6 * cIdx + 2 * r : ℕ) : ℝ) ((6 * cIdx + 2 * r + 2 : ℕ) : ℝ) := by
    have hne2 : bT cf ≠ ((6 * cIdx + 2 : ℕ) : ℝ) :=
      hne_even (paramZero (4 * n + 1)) ⟨6 * cIdx + 2, by omega⟩ (by dsimp only; omega)
    have hne4 : bT cf ≠ ((6 * cIdx + 4 : ℕ) : ℝ) :=
      hne_even (paramZero (4 * n + 1)) ⟨6 * cIdx + 4, by omega⟩ (by dsimp only; omega)
    rcases lt_or_gt_of_ne hne2 with h1 | h1
    · exact ⟨0, by omega, by push_cast; linarith, by simpa using h1⟩
    · rcases lt_or_gt_of_ne hne4 with h2 | h2
      · exact ⟨1, by omega, by push_cast at h1 ⊢; linarith, by push_cast at h2 ⊢; linarith⟩
      · exact ⟨2, by omega, by push_cast at h2 ⊢; linarith, by push_cast; linarith⟩
  obtain ⟨r, hr, hb_in⟩ := hr_ex
  -- By IVT (`stays_in_Ioo_of_ne`), `μ₂(p, 4c+2)` stays in `(6c + 2r, 6c + 2r + 2)` for ALL `p`!
  have hrow_lock : ∀ p : ParamIcc (4 * n + 1),
      (μ.toHomeomorph (p, tPeak cf)).2.1 ∈
        Set.Ioo ((6 * cIdx + 2 * r : ℕ) : ℝ) ((6 * cIdx + 2 * r + 2 : ℕ) : ℝ) := by
    have hf_cont : Continuous (fun p : ParamIcc (4 * n + 1) =>
        (μ.toHomeomorph (p, tPeak cf)).2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp
        (μ.toHomeomorph.continuous.comp (continuous_id.prodMk continuous_const)))
    exact stays_in_Ioo_of_ne hf_cont hb_in
      (fun p => hne_even p ⟨6 * cIdx + 2 * r, by omega⟩ (by dsimp only; omega))
      (fun p => hne_even p ⟨6 * cIdx + 2 * r + 2, by omega⟩ (by dsimp only; omega))
  -- Now evaluate literal `r` of clause `cIdx` at `(pX i, tPeak cf)`!
  have hcl_len : φ[cIdx].length = 3 := h3 φ[cIdx] (List.getElem_mem hcIdx)
  let lit := φ[cIdx][r]'(by omega)
  have hlit_mem : lit ∈ φ[cIdx] := List.getElem_mem (by omega)
  have hv_mem : lit.1 ∈ φ.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[cIdx], List.getElem_mem hcIdx, lit.2, hlit_mem⟩)
  obtain ⟨iIdx, hiIdx, hvi⟩ := List.getElem_of_mem hv_mem
  have hlit_eq : (φ.getD cIdx []).getD r (0, false) = (φ.distinctVars.getD iIdx 0, lit.2) := by
    have hcget : φ.getD cIdx [] = φ[cIdx] := by simp [List.getD_eq_getElem?_getD, hcIdx]
    have hrget : φ[cIdx].getD r (0, false) = lit := by
      simp [List.getD_eq_getElem?_getD, show r < φ[cIdx].length by omega, lit]
    have hvget : φ.distinctVars.getD iIdx 0 = lit.1 := by
      simp [List.getD_eq_getElem?_getD, hiIdx, hvi]
    rw [hcget, hrget, hvget]
  rw [Clause.eval_eq_true_iff]
  refine ⟨lit, hlit_mem, ?_⟩
  by_contra hne_pol
  let iFin : Fin n := ⟨iIdx, hiIdx⟩
  let pX : ParamIcc (4 * n + 1) :=
    ⟨((4 * iIdx + 3 : ℕ) : ℝ), Nat.cast_nonneg _,
      by exact_mod_cast (show 4 * iIdx + 3 ≤ 4 * n + 1 by omega)⟩
  have hband := hσ iFin (tPeak cf)
  dsimp only [iFin] at hband
  have hvget : φ.distinctVars.getD iIdx 0 = lit.1 := by
    simp [List.getD_eq_getElem?_getD, hiIdx, hvi]
  rw [hvget] at hband
  have ht_in := hrow_lock pX
  have hq_in : if lit.2 then
        (μ.toHomeomorph (pX, tPeak cf)).1.1 ∈
          Set.Icc ((4 * iIdx + 1 : ℕ) : ℝ) ((4 * iIdx + 3 : ℕ) : ℝ)
      else
        (μ.toHomeomorph (pX, tPeak cf)).1.1 ∈
          Set.Icc ((4 * iIdx + 3 : ℕ) : ℝ) ((4 * iIdx + 5 : ℕ) : ℝ) := by
    cases hpol : lit.2
    · have hst : σ lit.1 = true := by
        cases hs : σ lit.1
        · exact absurd (hs.trans hpol.symm) hne_pol
        · rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hst] at hband; simp only [↓reduceIte] at hband
      exact ⟨hband.1.le, hband.2.le⟩
    · have hsf : σ lit.1 = false := by
        cases hs : σ lit.1
        · rfl
        · exact absurd (hs.trans hpol.symm) hne_pol
      simp only [↓reduceIte]
      rw [hsf] at hband; simp only [Bool.false_eq_true, ↓reduceIte] at hband
      exact ⟨hband.1.le, hband.2.le⟩
  have hBle5 := hardMesh1DB_forbid_le_five φ hiIdx hcIdx hr hlit_eq ht_in.1.le ht_in.2.le hq_in
  have hA9 : (hardMesh1DA φ).eval pX.1 (tPeak cf).1 = 9 := by
    have h := hardMesh1DA_eval_grid φ ⟨4 * iIdx + 3, by omega⟩ ⟨4 * cIdx + 2, by omega⟩
    have hne0 : 4 * iIdx + 3 ≠ 0 := by omega
    have hmodp : (4 * iIdx + 3 - 1) % 4 = 2 := by omega
    have hmodt : (4 * cIdx + 2) % 4 = 2 := by omega
    simpa [pX, tPeak, cf, height1DA_ridge hne0 hmodp, hmodt] using h
  have hdist := (hpt pX (tPeak cf)).1
  rw [hA9] at hdist
  linarith [(abs_lt.mp hdist).2]

/-! ### 2D YES Direction: Satisfiable 3-CNF Implies `orientPreservingFrechetDist ≤ 2` -/

/-- **2D YES direction**: If a nonempty 3-CNF formula `φ` is satisfiable, then
`orientPreservingFrechetDist (hardMesh2DA φ) (hardMesh2DB φ) ≤ 2`. -/
theorem lem_fdOrient_sat (φ : CNF ℕ) (hne : φ ≠ []) (h3 : ∀ c ∈ φ, c.length = 3)
    (hsat : φ.Satisfiable) :
    orientPreservingFrechetDist (hardMesh2DA φ) (hardMesh2DB φ) ≤ 2 := by
  have hm : 0 < φ.length := List.length_pos_iff.mpr hne
  obtain ⟨σ, hσ⟩ := hsat
  have hchoice_ex : ∀ c : ℕ, ∃ r : ℕ, r < 3 ∧
      (c < φ.length → Literal.eval σ ((φ.getD c []).getD r (0, false)) = true) := by
    intro c
    by_cases hc : c < φ.length
    · have hcl : Clause.eval σ φ[c] = true :=
        (CNF.eval_eq_true_iff σ φ).mp hσ φ[c] (List.getElem_mem hc)
      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff σ φ[c]).mp hcl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hlen3 : φ[c].length = 3 := h3 φ[c] (List.getElem_mem hc)
      refine ⟨r, by omega, fun _ => ?_⟩
      have h1 : φ.getD c [] = φ[c] := by simp [List.getD_eq_getElem?_getD, hc]
      have h2 : φ[c].getD r (0, false) = φ[c][r] := by simp [List.getD_eq_getElem?_getD, hr]
      rw [h1, h2, Literal.eval_eq_true_iff]; exact hlev
    · exact ⟨0, by omega, fun h => absurd h hc⟩
  choose choice hchoice_lt hchoice_sat using hchoice_ex
  let π := satPosAlign φ σ
  let τ := satTimeAlign φ.length hm choice hchoice_lt
  have hK : 0 < 6 * φ.distinctVars.length + 1 := by omega
  have hL : 0 < 8 * φ.length := by omega
  have hneAC : Nonempty (AsyncConstMatching (4 * φ.distinctVars.length + 1)
      (4 * φ.distinctVars.length + 1) (4 * φ.length) (6 * φ.length)) :=
    ⟨⟨MonoHomeomorph.refl _, MonoHomeomorph.linear (by omega) (by omega)⟩⟩
  have hneAD : Nonempty (AsyncDynMatching (4 * φ.distinctVars.length + 1)
      (4 * φ.distinctVars.length + 1) (4 * φ.length) (6 * φ.length)) :=
    hneAC.elim fun μ => ⟨AsyncDynMatching.ofAsyncConst μ⟩
  refine (orientPreservingFrechetDist_le_asyncDyn hneAD _ _).trans
    ((asyncDynFrechetDist_le_asyncConst hneAC _ _).trans
      ((asyncConstFrechetDist_le_bimonotone (by omega) (by omega) (by omega) (by omega)
        (hardMesh2DA φ) (hardMesh2DB φ) (π.toBimonotonePath hK) (τ.toBimonotonePath hL)).trans ?_))
  rw [bimonotoneAsyncConstCost_pwlGridAlignment hK hL, identityFrechetDist_eq_max_vertices]
  refine Finset.sup'_le _ _ fun ⟨k, l⟩ _ => ?_
  have hkI : (k.1 : ℝ) ∈ Set.Icc (0 : ℝ) ((6 * φ.distinctVars.length + 1 : ℕ) : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.2⟩
  have hlI : (l.1 : ℝ) ∈ Set.Icc (0 : ℝ) ((8 * φ.length : ℕ) : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ l.2⟩
  have hA : ((hardMesh2DA φ).realignFst π τ).vertex k l =
      (hardMesh2DA φ).eval (π.fst k) (τ.fst l) := by
    rw [← ((hardMesh2DA φ).realignFst π τ).eval_grid k l,
      pwlRealign_eval_fst hK hL _ π τ ⟨k.1, hkI⟩ ⟨l.1, hlI⟩, pwlEval_grid, pwlEval_grid]
  have hB : ((hardMesh2DB φ).realignSnd π τ).vertex k l =
      (hardMesh2DB φ).eval (π.snd k) (τ.snd l) := by
    rw [← ((hardMesh2DB φ).realignSnd π τ).eval_grid k l,
      pwlRealign_eval_snd hK hL _ π τ ⟨k.1, hkI⟩ ⟨l.1, hlI⟩, pwlEval_grid, pwlEval_grid]
  dsimp only
  rw [hA, hB, norm_sub_R2LInf, quadMesh_eval_ofLp, quadMesh_eval_ofLp, quadMesh_eval_ofLp,
    quadMesh_eval_ofLp, quadMeshCoord_hardMesh2DA_0, quadMeshCoord_hardMesh2DB_0,
    quadMeshCoord_hardMesh2DA_1, quadMeshCoord_hardMesh2DB_1]
  refine max_le (satAlign_vertex_diff_le_two φ hm σ choice hchoice_lt hchoice_sat k l) ?_
  -- Check 2nd coord `|height2DA tA - height2DB tB| ≤ 2` for every `(tA, tB)` of `satTimeAlign`!
  obtain ⟨tA, tB, htA, htB, htf, hsf, hmod0, hpeak⟩ :=
    satTimeAlign_grid φ.length hm choice hchoice_lt l
  rw [htf, hsf, eval_hardMesh2DA_c1_indep φ (π.fst k) ⟨tA, by omega⟩,
    eval_hardMesh2DB_c1_eq, pwlEval_grid (6 * φ.length) _ ⟨tB, by omega⟩]
  have hm4 : tA % 4 < 4 := Nat.mod_lt tA (by omega)
  have hm6 : tB % 6 < 6 := Nat.mod_lt tB (by omega)
  unfold height2DA height2DB
  interval_cases h4 : tA % 4
  · have h6 : tB % 6 = 0 := hmod0.mp rfl
    rw [h6]; norm_num
  · have h6ne : tB % 6 ≠ 0 := mt hmod0.mpr (by omega)
    interval_cases h6 : tB % 6 <;> (try omega) <;> norm_num
  · have hodd : tB % 2 = 1 := (hpeak rfl).1
    interval_cases h6 : tB % 6 <;> (try omega) <;> norm_num
  · have h6ne : tB % 6 ≠ 0 := mt hmod0.mpr (by omega)
    interval_cases h6 : tB % 6 <;> (try omega) <;> norm_num

/-! ### Polynomial-Time Computability and Theorem `thm:fdOrient` -/

private theorem meshPairOrientDist_satGadget2D : meshPairOrientDist satGadget2D ≤ 2 := by
  unfold meshPairOrientDist satGadget2D; dsimp only
  let G : MeshGrid2D := [[(0, 0), (0, 0)], [(0, 0), (0, 0)]]
  let μ0 : OrientPreservingMatching (G.length - 1) (G.length - 1)
      ((G.headD []).length - 1) ((G.headD []).length - 1) :=
    OrientPreservingMatching.ofAsyncDyn (AsyncDynMatching.ofAsyncConst
      ⟨MonoHomeomorph.refl _, MonoHomeomorph.refl _⟩)
  refine (orientPreservingFrechetDist_le (gridToQuadMesh2D G) (gridToQuadMesh2D G) μ0).trans ?_
  refine (matchingCost_le_iff _ _ μ0.toHomeomorph.continuous).mpr fun ⟨p, t⟩ => ?_
  have hv : ∀ i k, (gridToQuadMesh2D G).vertex i k = 0 := by
    intro i k
    apply WithLp.ofLp_injective ⊤
    funext idx; fin_cases i <;> fin_cases k <;> fin_cases idx <;> simp [gridToQuadMesh2D, G, mkR2]
  have hzero : ∀ {P T : ℕ} (M : QuadMesh P T R2LInf),
      (∀ i k, M.vertex i k = 0) → ∀ x y, M.eval x y = 0 := by
    intro P T M hM x y; rw [M.eval_eq_pwlEval_x]
    exact norm_le_zero_iff.mp
      (norm_pwlEval_le (fun i => norm_pwlEval_le (fun j => by simp [hM i j]) y) x)
  dsimp only
  rw [hzero _ hv, hzero _ hv, sub_self, norm_zero]; norm_num

private theorem meshPairOrientDist_unsatGadget2D : 3 ≤ meshPairOrientDist unsatGadget2D := by
  unfold meshPairOrientDist unsatGadget2D; dsimp only
  let G1 : MeshGrid2D := [[(0, 0), (0, 0)], [(0, 0), (0, 0)]]
  let G2 : MeshGrid2D := [[(3, 0), (3, 0)], [(3, 0), (3, 0)]]
  have hneM : Nonempty (OrientPreservingMatching (G1.length - 1) (G2.length - 1)
      ((G1.headD []).length - 1) ((G2.headD []).length - 1)) :=
    ⟨OrientPreservingMatching.ofAsyncDyn (AsyncDynMatching.ofAsyncConst
      ⟨MonoHomeomorph.refl _, MonoHomeomorph.refl _⟩)⟩
  refine le_orientPreservingFrechetDist hneM (gridToQuadMesh2D G1) (gridToQuadMesh2D G2) fun μ => ?_
  have h0 := norm_sub_le_matchingCost (gridToQuadMesh2D G1) (gridToQuadMesh2D G2)
    μ.toHomeomorph.continuous (paramZero (G1.length - 1), paramZero ((G1.headD []).length - 1))
  dsimp only at h0 ⊢
  rw [μ.map_left, μ.map_bottom, paramZero_val, paramZero_val, paramZero_val, paramZero_val] at h0
  have hA0 : (gridToQuadMesh2D G1).eval 0 0 = mkR2 0 0 := by
    simpa [gridToQuadMesh2D, G1] using (gridToQuadMesh2D G1).eval_grid 0 0
  have hB0 : (gridToQuadMesh2D G2).eval 0 0 = mkR2 3 0 := by
    simpa [gridToQuadMesh2D, G2] using (gridToQuadMesh2D G2).eval_grid 0 0
  rw [hA0, hB0, norm_sub_R2LInf, mkR2_coord0, mkR2_coord0, mkR2_coord1, mkR2_coord1] at h0
  norm_num at h0; exact h0

@[fun_prop]
theorem computableInPolyTime_colA2 :
    ComputableInPolyTime colA2 encUnary (encList encNat) := by
  unfold colA2; fun_prop

@[fun_prop]
theorem computableInPolyTime_colB2 :
    ComputableInPolyTime colB2 encUnary (encList encNat) := by
  unfold colB2; fun_prop

@[fun_prop]
theorem computableInPolyTime_gridA2D :
    ComputableInPolyTime gridA2D encCNF (encList (encList (encPair encNat encNat))) := by
  unfold gridA2D; fun_prop

@[fun_prop]
theorem computableInPolyTime_gridB2D :
    ComputableInPolyTime gridB2D encCNF (encList (encList (encPair encNat encNat))) := by
  unfold gridB2D; fun_prop

/-- The 2D reduction `reduce2D : CNF ℕ → MeshGrid2D × MeshGrid2D` is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_reduce2D :
    ComputableInPolyTime reduce2D encCNF encMeshPair2D := by
  unfold reduce2D encMeshPair2D; fun_prop

/-- **Theorem `thm:fdOrient` (`main.tex:727–729`), NP-hardness form**:
Approximating the orientation-preserving Fréchet distance between two quadrilateral meshes
embedded in `ℝ²` under the maximum (`L^∞`) norm within factor `1.5` (`orientGap15`, `≤ 2` vs
`≥ 3`) is NP-hard. -/
theorem thm_fdOrient_npHard : PromiseProblem.NPHard encMeshPair2D orientGap15 := by
  refine (PromiseProblem.npHard_ofSet_iff.mpr ExactThreeSAT_npHard).trans
    ⟨reduce2D, computableInPolyTime_reduce2D, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rcases hφ with ⟨h3, hsat⟩
    have hall : (φ.all fun c => c.length == 3) = true :=
      List.all_eq_true.mpr fun c hc => beq_iff_eq.mpr (h3 c hc)
    unfold orientGap15; rw [PromiseProblem.mem_yes_gapMin]; unfold reduce2D
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hemp : φ.isEmpty = true
    · simp only [hemp, ↓reduceIte]; exact meshPairOrientDist_satGadget2D
    · have hempf : φ.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte, meshPairOrientDist_grid2D]
      exact lem_fdOrient_sat φ (List.isEmpty_eq_false_iff.mp hempf) h3 hsat
  · unfold orientGap15; rw [PromiseProblem.mem_no_gapMin_of_lt (by norm_num : (2 : ℝ) < 3)]
    unfold reduce2D
    by_cases hall : (φ.all fun c => c.length == 3) = true
    · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc =>
        beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
      have hunsat : ¬φ.Satisfiable := fun hs => hφ ⟨h3, hs⟩
      have hne : φ ≠ [] := fun hemp => hunsat ⟨fun _ => false, by simp [hemp, CNF.eval]⟩
      have hemp : φ.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp only [hemp, Bool.false_eq_true, ↓reduceIte, meshPairOrientDist_grid2D]
      exact lem_fdOrient_unsat φ hne h3 hunsat
    · have hallf : (φ.all fun c => c.length == 3) = false := Bool.eq_false_iff.mpr hall
      simp only [hallf, Bool.not_false, ↓reduceIte]
      exact meshPairOrientDist_unsatGadget2D

/-- **Theorem `thm:fdOrient` (`main.tex:727–729`)**: Unless `P = NP`, no polynomial-time algorithm
can approximate the orientation-preserving Fréchet distance between two quadrilateral meshes
embedded in `ℝ²` under the maximum (`L^∞`) norm within a factor `1.5` (i.e. decide `orientGap15`).
-/
theorem thm_fdOrient {α : Type} {enc : α ↪ List Bool} (hPneNP : P enc ≠ NP enc) :
    orientGap15 ∉ PromiseP encMeshPair2D :=
  thm_fdOrient_npHard.notMem_PromiseP hPneNP

end Papers.arxiv_1507_03819
