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

public import Papers.arxiv_1507_03819.IdentityAndConvexity
public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-SAT Height-Map Gadgets and Band-Locking Lemmas (`sec:hardness`)

This module constructs the Section 5 (`sec:hardness`, `main.tex:626–692`) 3-SAT height-map
gadgets and shared geometric band-locking lemmas of Buchin–Ophelders–Speckmann (`arXiv:1507.03819`),
used by both `Hardness1D` (`thm:fd3`, `thm:fd2`, `thm:fdApx`) and `Hardness2D` (`thm:fdOrient`):

* **Integer height-map encoding** (`MeshGrid1D`, `encMeshPair1D`, `gridToQuadMesh1D`): discrete
  pairs of integer-valued 1D quadrilateral meshes with framed binary list encoding, together with
  factor-`1.5` (`≤ 2` vs `≥ 3`) gap minimization promise problems `asyncConstGap15` and
  `asyncDynGap15`.
* **Reduction** (`gridA1D`, `gridB1D`, `reduce1D`, `hardMesh1DA`, `hardMesh1DB`): encodes an
  `ExactThreeSAT` instance `φ` with `n` distinct variables and `m` clauses into `(4n + 1) × 4m`
  and `(4n + 1) × 6m` height maps with valleys (`0`), red valleys (`3`), shoulders (`5`), ridges
  (`X_i = 6`, `F_i, T_i = 5`), peaks (`X_i = 9`, `F_i, T_i = 7`), and left clause-sync boundary
  (`p = 0`, alternating `3` and `9`), together with polynomial-time computability
  `computableInPolyTime_reduce1D`.
* **Shared block-interleaving & band-locking lemmas** (`interleave_blocks`, `stays_in_Ioo_of_ne`,
  `hardMesh1DB_sublevel_three`, `hardMesh1DB_left_sublevel_six`, `hardMesh1DB_forbid_le_five`,
  `orient_var_band_lock`): force every matching of cost `< 3` to induce a consistent Boolean
  assignment locking each variable ridge `X_i` into its true or false band.

## Main definitions

* `MeshGrid1D`, `encMeshPair1D`, `gridToQuadMesh1D`: discrete 1D mesh pair representation and
  standard binary list encoding.
* `hardMesh1DA`, `hardMesh1DB`, `reduce1D`: 3-SAT height-map gadget construction.
* `asyncConstGap15`, `asyncDynGap15`: factor-`1.5` gap minimization promise problems.

## Main results

* `meshPairAsyncConstDist_grid1D`, `meshPairAsyncDynDist_grid1D`: grid-to-`QuadMesh` equivalence.
* `computableInPolyTime_reduce1D`: polynomial-time computability of the 1D reduction.
* `interleave_blocks`, `hardMesh1DB_forbid_le_five`, `orient_var_band_lock`: shared band-locking
  lemmas for both 1D and 2D hardness proofs.

## References

* K. Buchin, T. Ophelders, B. Speckmann, *Computing the Similarity Between Moving Curves*,
  arXiv:1507.03819, Section 5 (`sec:hardness`).
-/

public section

namespace Papers.arxiv_1507_03819

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Discrete 1D Mesh Encoding and Factor-1.5 Gap Promise Problems -/

/-- A discrete 1D quadrilateral mesh encoded as a column-major table of integer heights. -/
abbrev MeshGrid1D := List (List ℕ)

/-- Standard binary framed-list encoding for pairs of discrete 1D quadrilateral meshes. -/
def encMeshPair1D : (MeshGrid1D × MeshGrid1D) ↪ List Bool :=
  encPair (encList (encList encNat)) (encList (encList encNat))

/-- Interpret a discrete `MeshGrid1D` as a `QuadMesh` in `ℝ`. -/
def gridToQuadMesh1D (G : MeshGrid1D) :
    QuadMesh (G.length - 1) ((G.headD []).length - 1) ℝ where
  vertex i k := (((G.getD i.1 []).getD k.1 0 : ℕ) : ℝ)

/-- Asynchronous constant Fréchet distance of a pair of discrete 1D meshes. -/
noncomputable def meshPairAsyncConstDist (p : MeshGrid1D × MeshGrid1D) : ℝ :=
  asyncConstFrechetDist (gridToQuadMesh1D p.1) (gridToQuadMesh1D p.2)

/-- Asynchronous dynamic Fréchet distance of a pair of discrete 1D meshes. -/
noncomputable def meshPairAsyncDynDist (p : MeshGrid1D × MeshGrid1D) : ℝ :=
  asyncDynFrechetDist (gridToQuadMesh1D p.1) (gridToQuadMesh1D p.2)

/-- Factor-`1.5` (`≤ 2` vs `≥ 3`) gap promise problem for asynchronous constant Fréchet distance
of 1D moving curves (`thm:fdApx`). -/
noncomputable def asyncConstGap15 : PromiseProblem (MeshGrid1D × MeshGrid1D) :=
  PromiseProblem.gapMin meshPairAsyncConstDist (fun _ => 2) (fun _ => 3)

/-- Factor-`1.5` (`≤ 2` vs `≥ 3`) gap promise problem for asynchronous dynamic Fréchet distance
of 1D moving curves (`thm:fdApx`). -/
noncomputable def asyncDynGap15 : PromiseProblem (MeshGrid1D × MeshGrid1D) :=
  PromiseProblem.gapMin meshPairAsyncDynDist (fun _ => 2) (fun _ => 3)

/-! ### 1D Height-Map Gadget Construction from a 3-CNF Formula -/

/-- Left boundary column (`p = 0`) of mesh `A`: `3` at `4c`, `9` at `4c + 1, 4c + 2, 4c + 3`. -/
def colA0 (m : ℕ) : List ℕ :=
  3 :: (List.range m).flatMap fun _ => [9, 9, 9, 3]

/-- Variable ridge column (`X_i`) of mesh `A`: `9` at `4c + 2`, `6` everywhere else. -/
def colAX (m : ℕ) : List ℕ :=
  6 :: (List.range m).flatMap fun _ => [6, 9, 6, 6]

/-- Left boundary column (`q = 0`) of mesh `B`: `3` at `6c`, `9` at `6c + 1..6c + 5`. -/
def colB0 (m : ℕ) : List ℕ :=
  3 :: (List.range m).flatMap fun _ => [9, 9, 9, 9, 9, 3]

/-- Ridge column (`F_v` for `forbidPol = true`, `T_v` for `forbidPol = false`) of mesh `B`:
`5` on even rows and on the forbidden disjunct's odd row, `7` on all other odd rows. -/
def colBRidge (φ : CNF ℕ) (v : ℕ) (forbidPol : Bool) : List ℕ :=
  5 :: φ.flatMap fun c =>
    [if c.getD 0 (0, false) == (v, forbidPol) then 5 else 7, 5,
     if c.getD 1 (0, false) == (v, forbidPol) then 5 else 7, 5,
     if c.getD 2 (0, false) == (v, forbidPol) then 5 else 7, 5]

/-- Discrete 1D height-map grid for moving curve `A` of a 3-CNF formula `φ`. -/
def gridA1D (φ : CNF ℕ) : MeshGrid1D :=
  let m := φ.length
  [colA0 m, List.replicate (4 * m + 1) 0] ++
    φ.distinctVars.flatMap fun _ =>
      [List.replicate (4 * m + 1) 5, colAX m,
       List.replicate (4 * m + 1) 5, List.replicate (4 * m + 1) 0]

/-- Discrete 1D height-map grid for moving curve `B` of a 3-CNF formula `φ`. -/
def gridB1D (φ : CNF ℕ) : MeshGrid1D :=
  let m := φ.length
  [colB0 m, List.replicate (6 * m + 1) 0] ++
    φ.distinctVars.flatMap fun v =>
      [colBRidge φ v true, List.replicate (6 * m + 1) 3,
       colBRidge φ v false, List.replicate (6 * m + 1) 0]

/-- Trivial YES gadget (distance `0 ≤ 2`) for the empty 3-CNF formula. -/
def satGadget1D : MeshGrid1D × MeshGrid1D :=
  ([[0, 0], [0, 0]], [[0, 0], [0, 0]])

/-- Trivial NO gadget (distance `3 ≥ 3`) for malformed non-3-CNF inputs. -/
def unsatGadget1D : MeshGrid1D × MeshGrid1D :=
  ([[0, 0], [0, 0]], [[3, 3], [3, 3]])

/-- Polynomial-time reduction from `ExactThreeSAT` to 1D moving-curve Fréchet distance. -/
def reduce1D (φ : CNF ℕ) : MeshGrid1D × MeshGrid1D :=
  if !(φ.all fun c => c.length == 3) then unsatGadget1D
  else if φ.isEmpty then satGadget1D
  else (gridA1D φ, gridB1D φ)

/-! ### Explicit Formula for the 1D Gadget Vertices -/

/-- Exact integer height of mesh `A` at grid point `(p, t)`. -/
def height1DA (p t : ℕ) : ℕ :=
  if p = 0 then (if t % 4 = 0 then 3 else 9)
  else match (p - 1) % 4 with
    | 0 => 0
    | 1 => 5
    | 2 => if t % 4 = 2 then 9 else 6
    | _ => 5

/-- Exact integer height of mesh `B` at grid point `(q, t)` for formula `φ`. -/
def height1DB (φ : CNF ℕ) (q t : ℕ) : ℕ :=
  if q = 0 then (if t % 6 = 0 then 3 else 9)
  else match (q - 1) % 4 with
    | 0 => 0
    | 1 =>
      let v := φ.distinctVars.getD ((q - 1) / 4) 0
      if t % 2 = 0 then 5
      else
        let c := φ.getD (t / 6) []
        let r := (t % 6) / 2
        if c.getD r (0, false) == (v, true) then 5 else 7
    | 2 => 3
    | _ =>
      let v := φ.distinctVars.getD ((q - 1) / 4) 0
      if t % 2 = 0 then 5
      else
        let c := φ.getD (t / 6) []
        let r := (t % 6) / 2
        if c.getD r (0, false) == (v, false) then 5 else 7

/-- Typed `(4n + 1) × (4m)` 1D gadget mesh `A` for formula `φ`. -/
def hardMesh1DA (φ : CNF ℕ) : QuadMesh (4 * φ.distinctVars.length + 1) (4 * φ.length) ℝ where
  vertex p t := (height1DA p.1 t.1 : ℝ)

/-- Typed `(4n + 1) × (6m)` 1D gadget mesh `B` for formula `φ`. -/
def hardMesh1DB (φ : CNF ℕ) : QuadMesh (4 * φ.distinctVars.length + 1) (6 * φ.length) ℝ where
  vertex q t := (height1DB φ q.1 t.1 : ℝ)

/-! ### Exact Equivalence Between `gridToQuadMesh1D (gridA1D/gridB1D φ)` and `hardMesh1DA/B` -/

private theorem length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ L, (f x).length = k) : (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a List.mem_cons_self, ih fun x hx => hk x (List.mem_cons_of_mem a hx)]
    ring

private theorem getD_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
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
        List.getElem?_append_left (by omega : idx < (f a).length),
        hdiv, hmod, List.getElem_cons_zero]
    · have hge : k ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - k < as.length * k := by
        have : (as.length + 1) * k = as.length * k + k := by ring
        omega
      have hdiv_pos : 0 < idx / k := Nat.div_pos hge hk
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
      have hcons : (a :: as)[idx / k]'(by
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] : idx < k * (as.length + 1))) =
          as[(idx - k) / k]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) := by
        simp only [hdiv_add, List.getElem_cons_succ]
      rw [hcons, hmod_sub]

theorem colA0_length (m : ℕ) : (colA0 m).length = 4 * m + 1 := by
  unfold colA0
  rw [List.length_cons, length_flatMap_const _ _ 4 (fun _ _ => rfl), List.length_range]; ring

theorem colAX_length (m : ℕ) : (colAX m).length = 4 * m + 1 := by
  unfold colAX
  rw [List.length_cons, length_flatMap_const _ _ 4 (fun _ _ => rfl), List.length_range]; ring

theorem colB0_length (m : ℕ) : (colB0 m).length = 6 * m + 1 := by
  unfold colB0
  rw [List.length_cons, length_flatMap_const _ _ 6 (fun _ _ => rfl), List.length_range]; ring

theorem colBRidge_length (φ : CNF ℕ) (v : ℕ) (b : Bool) :
    (colBRidge φ v b).length = 6 * φ.length + 1 := by
  unfold colBRidge
  rw [List.length_cons, length_flatMap_const _ _ 6 (fun _ _ => rfl)]; ring

theorem gridA1D_length (φ : CNF ℕ) : (gridA1D φ).length = 4 * φ.distinctVars.length + 2 := by
  unfold gridA1D; dsimp only
  rw [List.length_append, length_flatMap_const _ _ 4 (fun _ _ => rfl)]
  simp only [List.length_cons, List.length_nil]; ring

theorem gridB1D_length (φ : CNF ℕ) : (gridB1D φ).length = 4 * φ.distinctVars.length + 2 := by
  unfold gridB1D; dsimp only
  rw [List.length_append, length_flatMap_const _ _ 4 (fun _ _ => rfl)]
  simp only [List.length_cons, List.length_nil]; ring

theorem gridA1D_head_length (φ : CNF ℕ) : ((gridA1D φ).headD []).length = 4 * φ.length + 1 := by
  unfold gridA1D; simp only [List.cons_append, List.headD_cons, colA0_length]

theorem gridB1D_head_length (φ : CNF ℕ) : ((gridB1D φ).headD []).length = 6 * φ.length + 1 := by
  unfold gridB1D; simp only [List.cons_append, List.headD_cons, colB0_length]

private theorem colA0_getD (m t : ℕ) (ht : t ≤ 4 * m) :
    (colA0 m).getD t 0 = if t % 4 = 0 then 3 else 9 := by
  cases t with
  | zero => simp [colA0]
  | succ t' =>
    simp only [colA0, List.getD_cons_succ]
    rw [getD_flatMap_const (List.range m) _ 4 (by omega) (fun _ _ => rfl) 0 t'
      (by rw [List.length_range]; omega)]
    have hm : t' % 4 < 4 := Nat.mod_lt t' (by omega)
    interval_cases h : t' % 4 <;> simp [show (t' + 1) % 4 = (t' % 4 + 1) % 4 by omega, h]

private theorem colAX_getD (m t : ℕ) (ht : t ≤ 4 * m) :
    (colAX m).getD t 0 = if t % 4 = 2 then 9 else 6 := by
  cases t with
  | zero => simp [colAX]
  | succ t' =>
    simp only [colAX, List.getD_cons_succ]
    rw [getD_flatMap_const (List.range m) _ 4 (by omega) (fun _ _ => rfl) 0 t'
      (by rw [List.length_range]; omega)]
    have hm : t' % 4 < 4 := Nat.mod_lt t' (by omega)
    interval_cases h : t' % 4 <;> simp [show (t' + 1) % 4 = (t' % 4 + 1) % 4 by omega, h]

private theorem colB0_getD (m t : ℕ) (ht : t ≤ 6 * m) :
    (colB0 m).getD t 0 = if t % 6 = 0 then 3 else 9 := by
  cases t with
  | zero => simp [colB0]
  | succ t' =>
    simp only [colB0, List.getD_cons_succ]
    rw [getD_flatMap_const (List.range m) _ 6 (by omega) (fun _ _ => rfl) 0 t'
      (by rw [List.length_range]; omega)]
    have hm : t' % 6 < 6 := Nat.mod_lt t' (by omega)
    interval_cases h : t' % 6 <;> simp [show (t' + 1) % 6 = (t' % 6 + 1) % 6 by omega, h]

private theorem colBRidge_getD (φ : CNF ℕ) (v : ℕ) (b : Bool) (t : ℕ) (ht : t ≤ 6 * φ.length) :
    (colBRidge φ v b).getD t 0 =
      if t % 2 = 0 then 5
      else if (φ.getD (t / 6) []).getD ((t % 6) / 2) (0, false) == (v, b) then 5 else 7 := by
  cases t with
  | zero => simp [colBRidge]
  | succ t' =>
    simp only [colBRidge, List.getD_cons_succ]
    rw [getD_flatMap_const φ _ 6 (by omega) (fun _ _ => rfl) 0 t' (by omega)]
    have hq_lt : t' / 6 < φ.length := Nat.div_lt_of_lt_mul (by omega)
    have hget : φ[t' / 6]'hq_lt = φ.getD (t' / 6) [] := by
      simp [List.getD_eq_getElem?_getD, hq_lt]
    rw [hget]
    have hm : t' % 6 < 6 := Nat.mod_lt t' (by omega)
    interval_cases h : t' % 6
    · have h1 : (t' + 1) % 2 = 1 := by omega
      have h2 : (t' + 1) / 6 = t' / 6 := by omega
      have h3 : (t' + 1) % 6 / 2 = 0 := by omega
      simp [h1, h2, h3]
    · have h1 : (t' + 1) % 2 = 0 := by omega
      simp [h1]
    · have h1 : (t' + 1) % 2 = 1 := by omega
      have h2 : (t' + 1) / 6 = t' / 6 := by omega
      have h3 : (t' + 1) % 6 / 2 = 1 := by omega
      simp [h1, h2, h3]
    · have h1 : (t' + 1) % 2 = 0 := by omega
      simp [h1]
    · have h1 : (t' + 1) % 2 = 1 := by omega
      have h2 : (t' + 1) / 6 = t' / 6 := by omega
      have h3 : (t' + 1) % 6 / 2 = 2 := by omega
      simp [h1, h2, h3]
    · have h1 : (t' + 1) % 2 = 0 := by omega
      simp [h1]

theorem gridA1D_getD (φ : CNF ℕ) (p t : ℕ)
    (hp : p ≤ 4 * φ.distinctVars.length + 1) (ht : t ≤ 4 * φ.length) :
    ((gridA1D φ).getD p []).getD t 0 = height1DA p t := by
  unfold gridA1D height1DA; dsimp only
  cases p with
  | zero =>
    rw [List.cons_append, List.getD_cons_zero, colA0_getD φ.length t ht]; simp
  | succ p1 =>
    cases p1 with
    | zero =>
      have hlt : t < 4 * φ.length + 1 := by omega
      simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero,
        Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, Nat.zero_mod]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt]
    | succ p2 =>
      simp only [List.cons_append, List.getD_cons_succ, List.nil_append,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [getD_flatMap_const φ.distinctVars _ 4 (by omega) (fun _ _ => rfl) [] p2 (by omega)]
      have hlt : t < 4 * φ.length + 1 := by omega
      have hm : p2 % 4 < 4 := Nat.mod_lt p2 (by omega)
      interval_cases h : p2 % 4
      · have hmod : (p2 + 1) % 4 = 1 := by omega
        simp only [List.getD_cons_zero, hmod]
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt]
      · have hmod : (p2 + 1) % 4 = 2 := by omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, hmod]
        exact colAX_getD φ.length t ht
      · have hmod : (p2 + 1) % 4 = 3 := by omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, hmod]
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt]
      · have hmod : (p2 + 1) % 4 = 0 := by omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, hmod]
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt]

theorem gridB1D_getD (φ : CNF ℕ) (q t : ℕ)
    (hq : q ≤ 4 * φ.distinctVars.length + 1) (ht : t ≤ 6 * φ.length) :
    ((gridB1D φ).getD q []).getD t 0 = height1DB φ q t := by
  unfold gridB1D height1DB; dsimp only
  cases q with
  | zero =>
    rw [List.cons_append, List.getD_cons_zero, colB0_getD φ.length t ht]; simp
  | succ q1 =>
    cases q1 with
    | zero =>
      have hlt : t < 6 * φ.length + 1 := by omega
      simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero,
        Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, Nat.zero_mod]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt]
    | succ q2 =>
      simp only [List.cons_append, List.getD_cons_succ, List.nil_append,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [getD_flatMap_const φ.distinctVars _ 4 (by omega) (fun _ _ => rfl) [] q2 (by omega)]
      have hdiv_lt : q2 / 4 < φ.distinctVars.length := Nat.div_lt_of_lt_mul (by omega)
      have hgetv : φ.distinctVars[q2 / 4]'hdiv_lt = φ.distinctVars.getD (q2 / 4) 0 := by
        simp [List.getD_eq_getElem?_getD, hdiv_lt]
      rw [hgetv]
      have hlt : t < 6 * φ.length + 1 := by omega
      have hm : q2 % 4 < 4 := Nat.mod_lt q2 (by omega)
      interval_cases h : q2 % 4
      · have hmod : (q2 + 1) % 4 = 1 := by omega
        have hdiv : (q2 + 1) / 4 = q2 / 4 := by omega
        simp only [List.getD_cons_zero, hmod, hdiv]
        exact colBRidge_getD φ _ true t ht
      · have hmod : (q2 + 1) % 4 = 2 := by omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, hmod]
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt]
      · have hmod : (q2 + 1) % 4 = 3 := by omega
        have hdiv : (q2 + 1) / 4 = q2 / 4 := by omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, hmod, hdiv]
        exact colBRidge_getD φ _ false t ht
      · have hmod : (q2 + 1) % 4 = 0 := by omega
        simp only [List.getD_cons_succ, List.getD_cons_zero, hmod]
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hlt]

private theorem asyncConstFrechetDist_congr_dim {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {P₁ P₂ Q₁ Q₂ T₁ T₁' T₂ T₂' : ℕ}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hT₁ : T₁ = T₁') (hT₂ : T₂ = T₂')
    (A₁ : QuadMesh P₁ T₁ E) (A₂ : QuadMesh P₂ T₁' E)
    (B₁ : QuadMesh Q₁ T₂ E) (B₂ : QuadMesh Q₂ T₂' E)
    (hA : ∀ (i : Fin (P₁ + 1)) (k : Fin (T₁ + 1)),
      A₁.vertex i k = A₂.vertex ⟨i.1, by omega⟩ ⟨k.1, by omega⟩)
    (hB : ∀ (j : Fin (Q₁ + 1)) (l : Fin (T₂ + 1)),
      B₁.vertex j l = B₂.vertex ⟨j.1, by omega⟩ ⟨l.1, by omega⟩) :
    asyncConstFrechetDist A₁ B₁ = asyncConstFrechetDist A₂ B₂ := by
  subst hP; subst hQ; subst hT₁; subst hT₂
  have hAe : A₁ = A₂ := QuadMesh.ext (funext fun i => funext fun k => hA i k)
  have hBe : B₁ = B₂ := QuadMesh.ext (funext fun j => funext fun l => hB j l)
  rw [hAe, hBe]

private theorem asyncDynFrechetDist_congr_dim {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {P₁ P₂ Q₁ Q₂ T₁ T₁' T₂ T₂' : ℕ}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hT₁ : T₁ = T₁') (hT₂ : T₂ = T₂')
    (A₁ : QuadMesh P₁ T₁ E) (A₂ : QuadMesh P₂ T₁' E)
    (B₁ : QuadMesh Q₁ T₂ E) (B₂ : QuadMesh Q₂ T₂' E)
    (hA : ∀ (i : Fin (P₁ + 1)) (k : Fin (T₁ + 1)),
      A₁.vertex i k = A₂.vertex ⟨i.1, by omega⟩ ⟨k.1, by omega⟩)
    (hB : ∀ (j : Fin (Q₁ + 1)) (l : Fin (T₂ + 1)),
      B₁.vertex j l = B₂.vertex ⟨j.1, by omega⟩ ⟨l.1, by omega⟩) :
    asyncDynFrechetDist A₁ B₁ = asyncDynFrechetDist A₂ B₂ := by
  subst hP; subst hQ; subst hT₁; subst hT₂
  have hAe : A₁ = A₂ := QuadMesh.ext (funext fun i => funext fun k => hA i k)
  have hBe : B₁ = B₂ := QuadMesh.ext (funext fun j => funext fun l => hB j l)
  rw [hAe, hBe]

theorem meshPairAsyncConstDist_grid1D (φ : CNF ℕ) :
    meshPairAsyncConstDist (gridA1D φ, gridB1D φ) =
      asyncConstFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) := by
  refine asyncConstFrechetDist_congr_dim
    (by rw [gridA1D_length]; omega) (by rw [gridB1D_length]; omega)
    (by rw [gridA1D_head_length]; omega) (by rw [gridB1D_head_length]; omega) _ _ _ _ ?_ ?_
  · intro i k
    have hi : i.1 ≤ 4 * φ.distinctVars.length + 1 := by
      have h := gridA1D_length φ; have hi' := i.2; dsimp only at hi'; omega
    have hk : k.1 ≤ 4 * φ.length := by
      have h := gridA1D_head_length φ; have hk' := k.2; dsimp only at hk'; omega
    simp only [gridToQuadMesh1D, hardMesh1DA, gridA1D_getD φ i.1 k.1 hi hk]
  · intro j l
    have hj : j.1 ≤ 4 * φ.distinctVars.length + 1 := by
      have h := gridB1D_length φ; have hj' := j.2; dsimp only at hj'; omega
    have hl : l.1 ≤ 6 * φ.length := by
      have h := gridB1D_head_length φ; have hl' := l.2; dsimp only at hl'; omega
    simp only [gridToQuadMesh1D, hardMesh1DB, gridB1D_getD φ j.1 l.1 hj hl]

theorem meshPairAsyncDynDist_grid1D (φ : CNF ℕ) :
    meshPairAsyncDynDist (gridA1D φ, gridB1D φ) =
      asyncDynFrechetDist (hardMesh1DA φ) (hardMesh1DB φ) := by
  refine asyncDynFrechetDist_congr_dim
    (by rw [gridA1D_length]; omega) (by rw [gridB1D_length]; omega)
    (by rw [gridA1D_head_length]; omega) (by rw [gridB1D_head_length]; omega) _ _ _ _ ?_ ?_
  · intro i k
    have hi : i.1 ≤ 4 * φ.distinctVars.length + 1 := by
      have h := gridA1D_length φ; have hi' := i.2; dsimp only at hi'; omega
    have hk : k.1 ≤ 4 * φ.length := by
      have h := gridA1D_head_length φ; have hk' := k.2; dsimp only at hk'; omega
    simp only [gridToQuadMesh1D, hardMesh1DA, gridA1D_getD φ i.1 k.1 hi hk]
  · intro j l
    have hj : j.1 ≤ 4 * φ.distinctVars.length + 1 := by
      have h := gridB1D_length φ; have hj' := j.2; dsimp only at hj'; omega
    have hl : l.1 ≤ 6 * φ.length := by
      have h := gridB1D_head_length φ; have hl' := l.2; dsimp only at hl'; omega
    simp only [gridToQuadMesh1D, hardMesh1DB, gridB1D_getD φ j.1 l.1 hj hl]

/-! ### Shared Block-Interleaving and Evaluation Helpers (Reused by `Hardness2D`) -/

/-- General strictly-monotone block interleaving lemma: if `a 0 < b 0 < a 1 < ⋯ < a K` lie in
`D`, `{x ∈ D | g x < c} ⊆ ⋃ j, I j` with ordered blocks `I 0 < I 1 < ⋯ < I K` on which `{g < c}`
is order-connected, `g (a i) < c`, and `c ≤ g (b i)`, then `a i ∈ I i` for every `i`. -/
theorem interleave_blocks {K : ℕ} {D : Set ℝ} {g : ℝ → ℝ} {c : ℝ}
    {I : Fin (K + 1) → Set ℝ}
    (hcover : ∀ x ∈ D, g x < c → ∃ j : Fin (K + 1), x ∈ I j)
    (hsep : ∀ j₁ j₂ : Fin (K + 1), j₁ < j₂ → ∀ x ∈ I j₁, ∀ y ∈ I j₂, x < y)
    (hord : ∀ (j : Fin (K + 1)) (x y z : ℝ),
      x ∈ I j → y ∈ I j → g x < c → g y < c → x ≤ z → z ≤ y → g z < c)
    {a : Fin (K + 1) → ℝ} {b : Fin K → ℝ}
    (haD : ∀ i, a i ∈ D) (hga : ∀ i, g (a i) < c) (hgb : ∀ i, c ≤ g (b i))
    (hab : ∀ i : Fin K, a i.castSucc < b i ∧ b i < a i.succ) :
    ∀ i : Fin (K + 1), a i ∈ I i := by
  have hex : ∀ i : Fin (K + 1), ∃ j : Fin (K + 1), a i ∈ I j := fun i => hcover _ (haD i) (hga i)
  choose f hf using hex
  have hf_strict : StrictMono f := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hgb_lt : g (b i) < c :=
        hord (f i.succ) (a i.castSucc) (a i.succ) (b i)
          (heq ▸ hf i.castSucc) (hf i.succ) (hga i.castSucc) (hga i.succ)
          (hab i).1.le (hab i).2.le
      linarith [hgb i]
    · have hgt : a i.succ < a i.castSucc := hsep _ _ hlt _ (hf i.succ) _ (hf i.castSucc)
      linarith [(hab i).1, (hab i).2]
  have hf_id : ∀ i : Fin (K + 1), f i = i := by
    have hge : ∀ k : ℕ, ∀ hk : k < K + 1, k ≤ (f ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf_strict (show k < k + 1 by omega)
        have hprev := ih (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
    have hle : ∀ d : ℕ, ∀ k : ℕ, ∀ hk : k < K + 1, K - k = d → (f ⟨k, hk⟩).1 ≤ k := by
      intro d
      induction d with
      | zero =>
        intro k hk hd
        have : (f ⟨k, hk⟩).1 ≤ K := Nat.le_of_lt_succ (f ⟨k, hk⟩).2
        omega
      | succ d ih =>
        intro k hk hd
        have hk1 : k + 1 < K + 1 := by omega
        have hlt : f ⟨k, hk⟩ < f ⟨k + 1, hk1⟩ := hf_strict (show k < k + 1 by omega)
        have hnext := ih (k + 1) hk1 (by omega)
        exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hnext)
    intro i
    apply Fin.ext
    exact le_antisymm (hle (K - i.1) i.1 i.2 rfl) (hge i.1 i.2)
  intro i
  have hfi := hf i
  rwa [hf_id i] at hfi

/-- Pointwise evaluation of a `QuadMesh` in `ℝ` on a cell `[i, i+1] × [k, k+1]` lies between the
minimum and maximum of its four corner vertices. -/
theorem quadMesh_eval_cell_bounds {P T i k : ℕ} (hi : i < P) (hk : k < T)
    (M : QuadMesh P T ℝ) {x t lo hiB : ℝ}
    (hx0 : (i : ℝ) ≤ x) (hx1 : x ≤ (i : ℝ) + 1)
    (ht0 : (k : ℝ) ≤ t) (ht1 : t ≤ (k : ℝ) + 1)
    (h00 : lo ≤ M.vertex ⟨i, by omega⟩ ⟨k, by omega⟩ ∧
           M.vertex ⟨i, by omega⟩ ⟨k, by omega⟩ ≤ hiB)
    (h01 : lo ≤ M.vertex ⟨i, by omega⟩ ⟨k + 1, by omega⟩ ∧
           M.vertex ⟨i, by omega⟩ ⟨k + 1, by omega⟩ ≤ hiB)
    (h10 : lo ≤ M.vertex ⟨i + 1, by omega⟩ ⟨k, by omega⟩ ∧
           M.vertex ⟨i + 1, by omega⟩ ⟨k, by omega⟩ ≤ hiB)
    (h11 : lo ≤ M.vertex ⟨i + 1, by omega⟩ ⟨k + 1, by omega⟩ ∧
           M.vertex ⟨i + 1, by omega⟩ ⟨k + 1, by omega⟩ ≤ hiB) :
    lo ≤ M.eval x t ∧ M.eval x t ≤ hiB := by
  rw [M.eval_cell hi hk hx0 hx1 ht0 ht1]
  simp only [smul_eq_mul]
  set u := x - (i : ℝ)
  set v := t - (k : ℝ)
  have hu0 : 0 ≤ u := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hv1 : 0 ≤ 1 - v := by linarith
  have w00 : 0 ≤ (1 - u) * (1 - v) := mul_nonneg hu1 hv1
  have w01 : 0 ≤ (1 - u) * v := mul_nonneg hu1 hv0
  have w10 : 0 ≤ u * (1 - v) := mul_nonneg hu0 hv1
  have w11 : 0 ≤ u * v := mul_nonneg hu0 hv0
  have hsum : (1 - u) * (1 - v) + (1 - u) * v + u * (1 - v) + u * v = 1 := by ring
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h00.1 w00, mul_le_mul_of_nonneg_left h01.1 w01,
      mul_le_mul_of_nonneg_left h10.1 w10, mul_le_mul_of_nonneg_left h11.1 w11]
  · nlinarith [mul_le_mul_of_nonneg_left h00.2 w00, mul_le_mul_of_nonneg_left h01.2 w01,
      mul_le_mul_of_nonneg_left h10.2 w10, mul_le_mul_of_nonneg_left h11.2 w11]

/-- For fixed `x = p` (integer), `M.eval p t` for `t ∈ [k, k+1]` is linear between
`M.vertex p k` and `M.vertex p (k+1)`. -/
theorem quadMesh_eval_vert_edge {P T k : ℕ} (hk : k < T) (M : QuadMesh P T ℝ)
    (p : Fin (P + 1)) {t : ℝ} (ht0 : (k : ℝ) ≤ t) (ht1 : t ≤ (k : ℝ) + 1) :
    M.eval (p : ℝ) t =
      (1 - (t - (k : ℝ))) * M.vertex p ⟨k, by omega⟩ +
      (t - (k : ℝ)) * M.vertex p ⟨k + 1, by omega⟩ := by
  have hlin : t = (1 - (t - (k : ℝ))) * (k : ℝ) + (t - (k : ℝ)) * ((k : ℝ) + 1) := by ring
  conv_lhs => rw [hlin]
  rw [M.eval_affine_t hk (p : ℝ) le_rfl (by linarith) (by linarith) le_rfl
    (by linarith) (by linarith) (by ring)]
  have hk0 : (k : ℝ) = ((⟨k, by omega⟩ : Fin (T + 1)) : ℝ) := rfl
  have hk1 : (k : ℝ) + 1 = ((⟨k + 1, by omega⟩ : Fin (T + 1)) : ℝ) := by push_cast; rfl
  rw [hk1, hk0, M.eval_grid, M.eval_grid]
  simp only [smul_eq_mul]

/-- For fixed `t ∈ [0, T]`, `M.eval x t` for `x ∈ [i, i+1]` is linear between `M.eval i t` and
`M.eval (i+1) t`. -/
theorem quadMesh_eval_horiz_seg {P T i : ℕ} (hi : i < P) (M : QuadMesh P T ℝ)
    (t : ℝ) {x : ℝ} (hx0 : (i : ℝ) ≤ x) (hx1 : x ≤ (i : ℝ) + 1) :
    M.eval x t =
      (1 - (x - (i : ℝ))) * M.eval (i : ℝ) t + (x - (i : ℝ)) * M.eval ((i : ℝ) + 1) t := by
  have hlin : x = (1 - (x - (i : ℝ))) * (i : ℝ) + (x - (i : ℝ)) * ((i : ℝ) + 1) := by ring
  conv_lhs => rw [hlin]
  rw [M.eval_affine_x hi t le_rfl (by linarith) (by linarith) le_rfl
    (by linarith) (by linarith) (by ring)]
  simp only [smul_eq_mul]

/-- Bounds on the vertical columns of `hardMesh1DB φ` at ANY timestamp `t ∈ [0, 6m]`. -/
theorem hardMesh1DB_col_bounds (φ : CNF ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (6 * φ.length)) :
    let B := hardMesh1DB φ
    let n := φ.distinctVars.length
    (3 ≤ B.eval 0 t ∧ B.eval 0 t ≤ 9) ∧
    (∀ j : Fin (n + 1), B.eval ((4 * j.1 + 1 : ℕ) : ℝ) t = 0) ∧
    (∀ j : Fin n, 5 ≤ B.eval ((4 * j.1 + 2 : ℕ) : ℝ) t ∧
      B.eval ((4 * j.1 + 2 : ℕ) : ℝ) t ≤ 7) ∧
    (∀ j : Fin n, B.eval ((4 * j.1 + 3 : ℕ) : ℝ) t = 3) ∧
    (∀ j : Fin n, 5 ≤ B.eval ((4 * j.1 + 4 : ℕ) : ℝ) t ∧
      B.eval ((4 * j.1 + 4 : ℕ) : ℝ) t ≤ 7) := by
  intro B n
  have hcol : ∀ (q : Fin (4 * n + 1 + 1)) (lo hi : ℝ),
      (∀ k : Fin (6 * φ.length + 1), lo ≤ (height1DB φ q.1 k.1 : ℝ) ∧
        (height1DB φ q.1 k.1 : ℝ) ≤ hi) →
      lo ≤ B.eval (q : ℝ) t ∧ B.eval (q : ℝ) t ≤ hi := by
    intro q lo hi hbd
    rcases Nat.eq_zero_or_pos (6 * φ.length) with hm0 | hmpos
    · have hml0 : φ.length = 0 := by omega
      have ht0 : t = 0 := le_antisymm (by simpa [hml0] using ht.2) ht.1
      rw [ht0]
      have h0 : B.eval (q : ℝ) (0 : ℝ) = (height1DB φ q.1 0 : ℝ) := by
        simpa [B, hardMesh1DB] using B.eval_grid q 0
      rw [h0]; exact hbd 0
    · obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hmpos (by simpa using ht)
      rw [quadMesh_eval_vert_edge hk B q hk0 hk1]
      have h1 := hbd ⟨k, by omega⟩
      have h2 := hbd ⟨k + 1, by omega⟩
      change lo ≤ _ ∧ _ ≤ hi
      simp only [B, hardMesh1DB]
      constructor <;> nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hcol ⟨0, by omega⟩ 3 9 fun k => by
      simp only [height1DB, ↓reduceIte]; split_ifs <;> norm_num
  · intro j
    have h := hcol ⟨4 * j.1 + 1, by omega⟩ 0 0 fun k => by
      unfold height1DB
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.mul_mod_right]
      norm_num
    exact le_antisymm h.2 h.1
  · intro j
    refine hcol ⟨4 * j.1 + 2, by omega⟩ 5 7 fun k => ?_
    unfold height1DB
    have hne : 4 * j.1 + 2 ≠ 0 := by omega
    have hmod : (4 * j.1 + 2 - 1) % 4 = 1 := by omega
    simp only [hne, ↓reduceIte, hmod]
    split_ifs <;> norm_num
  · intro j
    have h := hcol ⟨4 * j.1 + 3, by omega⟩ 3 3 fun k => by
      unfold height1DB
      have hne : 4 * j.1 + 3 ≠ 0 := by omega
      have hmod : (4 * j.1 + 3 - 1) % 4 = 2 := by omega
      simp only [hne, ↓reduceIte, hmod]
      norm_num
    exact le_antisymm h.2 h.1
  · intro j
    refine hcol ⟨4 * j.1 + 4, by omega⟩ 5 7 fun k => ?_
    unfold height1DB
    have hne : 4 * j.1 + 4 ≠ 0 := by omega
    have hmod : (4 * j.1 + 4 - 1) % 4 = 3 := by omega
    simp only [hne, ↓reduceIte, hmod]
    split_ifs <;> norm_num

/-- At ANY timestamp `t ∈ [0, 6m]`, if `(hardMesh1DB φ).eval q t < 3` (`q ∈ [0, 4n+1]`), then
`q ∈ (4j, 4j + 2)` for some `j ≤ n`; and on each `[4j, 4j+2]`, `q ↦ B.eval q t` decreases on
`[4j, 4j+1]` to `0` and increases on `[4j+1, 4j+2]` from `0`. -/
theorem hardMesh1DB_sublevel_three (φ : CNF ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (6 * φ.length)) :
    let B := hardMesh1DB φ
    let n := φ.distinctVars.length
    (∀ q ∈ Set.Icc (0 : ℝ) (4 * n + 1 : ℕ), B.eval q t < 3 →
      ∃ j : Fin (n + 1), q ∈ Set.Ioo ((4 * j.1 : ℕ) : ℝ) ((4 * j.1 + 2 : ℕ) : ℝ)) ∧
    (∀ (j : Fin (n + 1)) (x y z : ℝ),
      x ∈ Set.Ioo ((4 * j.1 : ℕ) : ℝ) ((4 * j.1 + 2 : ℕ) : ℝ) →
      y ∈ Set.Ioo ((4 * j.1 : ℕ) : ℝ) ((4 * j.1 + 2 : ℕ) : ℝ) →
      B.eval x t < 3 → B.eval y t < 3 → x ≤ z → z ≤ y → B.eval z t < 3) ∧
    (∀ (j : Fin (n + 1)) (x z : ℝ),
      x ∈ Set.Ioo ((4 * j.1 : ℕ) : ℝ) ((4 * j.1 + 2 : ℕ) : ℝ) →
      B.eval x t < 3 → x < z → 3 ≤ B.eval z t → ((4 * j.1 + 1 : ℕ) : ℝ) < z) ∧
    (∀ (j : Fin (n + 1)) (y z : ℝ),
      y ∈ Set.Ioo ((4 * j.1 : ℕ) : ℝ) ((4 * j.1 + 2 : ℕ) : ℝ) →
      B.eval y t < 3 → z < y → 3 ≤ B.eval z t → z < ((4 * j.1 + 1 : ℕ) : ℝ)) := by
  intro B n
  obtain ⟨hB0, hBV, hBF, hBR, hBT⟩ := hardMesh1DB_col_bounds φ ht
  have hPpos : 0 < 4 * n + 1 := by omega
  have hleft_dec : ∀ (j : Fin (n + 1)) {x z : ℝ},
      ((4 * j.1 : ℕ) : ℝ) ≤ x → x ≤ z → z ≤ ((4 * j.1 + 1 : ℕ) : ℝ) →
      B.eval z t ≤ B.eval x t := by
    intro j x z hx hxz hz
    have hcell : 4 * j.1 < 4 * n + 1 := by omega
    have h4j_ge : 0 ≤ B.eval ((4 * j.1 : ℕ) : ℝ) t := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simp only [hj0, mul_zero, Nat.cast_zero]; linarith [hB0.1]
      · have hT := (hBT ⟨j.1 - 1, by omega⟩).1
        have heq : 4 * (j.1 - 1) + 4 = 4 * j.1 := by omega
        rw [heq] at hT; linarith
    have hx1 : x ≤ ((4 * j.1 : ℕ) : ℝ) + 1 := by push_cast at hz ⊢; linarith
    have hz1 : z ≤ ((4 * j.1 : ℕ) : ℝ) + 1 := by push_cast at hz ⊢; linarith
    rw [quadMesh_eval_horiz_seg hcell B t hx hx1,
      quadMesh_eval_horiz_seg hcell B t (hx.trans hxz) hz1]
    have hV : B.eval (((4 * j.1 : ℕ) : ℝ) + 1) t = 0 := by
      have hcast : (((4 * j.1 : ℕ) : ℝ) + 1) = ((4 * j.1 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; exact hBV j
    rw [hV]; nlinarith
  have hright_inc : ∀ (j : Fin (n + 1)) {z y : ℝ},
      ((4 * j.1 + 1 : ℕ) : ℝ) ≤ z → z ≤ y → y ≤ ((4 * j.1 + 2 : ℕ) : ℝ) →
      y ≤ ((4 * n + 1 : ℕ) : ℝ) → B.eval z t ≤ B.eval y t := by
    intro j z y hz hzy hy hyP
    by_cases hj : j.1 < n
    · have hcell : 4 * j.1 + 1 < 4 * n + 1 := by omega
      have hF : 0 ≤ B.eval (((4 * j.1 + 1 : ℕ) : ℝ) + 1) t := by
        have hcast : (((4 * j.1 + 1 : ℕ) : ℝ) + 1) = ((4 * j.1 + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]; linarith [(hBF ⟨j.1, hj⟩).1]
      have hz1 : z ≤ ((4 * j.1 + 1 : ℕ) : ℝ) + 1 := by push_cast at hy ⊢; linarith
      have hy1 : y ≤ ((4 * j.1 + 1 : ℕ) : ℝ) + 1 := by push_cast at hy ⊢; linarith
      rw [quadMesh_eval_horiz_seg hcell B t hz hz1,
        quadMesh_eval_horiz_seg hcell B t (hz.trans hzy) hy1]
      rw [hBV j]; nlinarith
    · have hjeq : j.1 = n := by omega
      have hzeq : z = y := by push_cast [hjeq] at hz hyP; linarith
      rw [hzeq]
  have hright_inc_all : ∀ (j : Fin (n + 1)) {z y : ℝ},
      ((4 * j.1 + 1 : ℕ) : ℝ) ≤ z → z ≤ y → y < ((4 * j.1 + 2 : ℕ) : ℝ) →
      B.eval z t ≤ B.eval y t := by
    intro j z y hz hzy hy
    by_cases hj : j.1 < n
    · exact hright_inc j hz hzy hy.le
        (hy.le.trans (by exact_mod_cast (show 4 * j.1 + 2 ≤ 4 * n + 1 by omega)))
    · have hjeq : j.1 = n := by omega
      -- Outside `[0, 4n+1]`, `eval` is clamped to `4n+1` where `B = 0`
      have hclamp : ∀ w : ℝ, ((4 * n + 1 : ℕ) : ℝ) ≤ w → B.eval w t = 0 := by
        intro w hw
        rw [B.eval_eq_pwlEval_x, pwlEval_clamp]
        have hmin : min ((4 * n + 1 : ℕ) : ℝ) w = ((4 * n + 1 : ℕ) : ℝ) := min_eq_left hw
        have hmax : max (0 : ℝ) ((4 * n + 1 : ℕ) : ℝ) = ((4 * n + 1 : ℕ) : ℝ) :=
          max_eq_right (Nat.cast_nonneg _)
        rw [hmin, hmax, ← B.eval_eq_pwlEval_x]
        exact hBV ⟨n, Nat.lt_succ_self n⟩
      rw [hclamp z (by simpa [hjeq] using hz), hclamp y (by simpa [hjeq] using hz.trans hzy)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq hlt
    obtain ⟨i, hi, hi0, hi1⟩ := exists_unit_cell hPpos hq
    rw [quadMesh_eval_horiz_seg hi B t hi0 hi1] at hlt
    by_cases h0 : i = 0
    · subst h0
      refine ⟨0, ?_, ?_⟩
      · simp only [Fin.val_zero, mul_zero, Nat.cast_zero]
        by_contra hq0; push Not at hq0
        have hqeq : q = 0 := le_antisymm hq0 (by simpa using hi0)
        rw [hqeq] at hlt; simp only [Nat.cast_zero, sub_self, sub_zero, zero_mul, add_zero,
          one_mul] at hlt
        linarith [hB0.1]
      · change q < ((2 : ℕ) : ℝ); push_cast at hi1 ⊢; linarith
    · have hm : (i - 1) % 4 < 4 := Nat.mod_lt (i - 1) (by omega)
      interval_cases hmod : (i - 1) % 4
      · -- `i = 4j + 1`, `q ∈ [4j+1, 4j+2]`
        let j : Fin (n + 1) := ⟨(i - 1) / 4, by omega⟩
        have hieq : i = 4 * j.1 + 1 := by dsimp only [j]; omega
        have hi_cast : (i : ℝ) = ((4 * j.1 : ℕ) : ℝ) + 1 := by rw [hieq]; push_cast; ring
        refine ⟨j, by linarith, ?_⟩
        by_contra hge; push Not at hge
        have h2_cast : ((4 * j.1 + 2 : ℕ) : ℝ) = (i : ℝ) + 1 := by rw [hieq]; push_cast; ring
        have hqeq : q = (i : ℝ) + 1 := by linarith
        rw [hqeq] at hlt
        have hF := (hBF ⟨j.1, by omega⟩).1
        have heq2 : ((4 * j.1 + 2 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast [hieq]; ring
        rw [heq2] at hF; linarith
      · -- `i = 4j + 2`, `q ∈ [4j+2, 4j+3]`: `B ≥ 3` everywhere!
        exfalso
        let j : Fin n := ⟨(i - 1) / 4, by omega⟩
        have hieq : i = 4 * j.1 + 2 := by dsimp only [j]; omega
        have h1 : 3 ≤ B.eval (i : ℝ) t := by rw [hieq]; linarith [(hBF j).1]
        have h2 : 3 ≤ B.eval ((i : ℝ) + 1) t := by
          have : ((4 * j.1 + 3 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast [hieq]; ring
          rw [← this, hBR j]
        nlinarith
      · -- `i = 4j + 3`, `q ∈ [4j+3, 4j+4]`: `B ≥ 3` everywhere!
        exfalso
        let j : Fin n := ⟨(i - 1) / 4, by omega⟩
        have hieq : i = 4 * j.1 + 3 := by dsimp only [j]; omega
        have h1 : 3 ≤ B.eval (i : ℝ) t := by rw [hieq, hBR j]
        have h2 : 3 ≤ B.eval ((i : ℝ) + 1) t := by
          have : ((4 * j.1 + 4 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast [hieq]; ring
          rw [← this]; linarith [(hBT j).1]
        nlinarith
      · -- `i = 4j + 4`, `q ∈ [4j+4, 4j+5]` → valley `j + 1`!
        let j : Fin (n + 1) := ⟨(i - 1) / 4 + 1, by omega⟩
        have hieq : i = 4 * j.1 := by dsimp only [j]; omega
        refine ⟨j, ?_, by push_cast [← hieq]; linarith⟩
        by_contra hle; push Not at hle
        have hqeq : q = (i : ℝ) := by
          rw [hieq]; linarith [show ((4 * j.1 : ℕ) : ℝ) ≤ q from hieq ▸ hi0]
        rw [hqeq] at hlt
        have hT := (hBT ⟨j.1 - 1, by omega⟩).1
        have heq4 : 4 * (j.1 - 1) + 4 = i := by omega
        rw [heq4] at hT; linarith
  · intro j x y z hx hy hBx hBy hxz hzy
    by_cases hz : z ≤ ((4 * j.1 + 1 : ℕ) : ℝ)
    · exact (hleft_dec j hx.1.le hxz hz).trans_lt hBx
    · exact (hright_inc_all j (le_of_not_ge hz) hzy hy.2).trans_lt hBy
  · intro j x z hx hBx hxz hBz
    by_contra hle; push Not at hle
    linarith [hleft_dec j hx.1.le hxz.le hle]
  · intro j y z hy hBy hzy hBz
    by_contra hle; push Not at hle
    linarith [hright_inc_all j hle hzy.le hy.2]

/-- On the left boundary `q = 0`, sublevel set `{t ∈ [0, 6m] | B(0, t) < 6}` is covered by
disjoint order-connected intervals `(6c - 1, 6c + 1)` around `6c`, with `B(0, ·)` decreasing on
`[6c - 1, 6c]` and increasing on `[6c, 6c + 1]`. -/
theorem hardMesh1DB_left_sublevel_six (φ : CNF ℕ) (hm : 0 < φ.length) :
    let B := hardMesh1DB φ
    let m := φ.length
    (∀ t ∈ Set.Icc (0 : ℝ) (6 * m : ℕ), B.eval 0 t < 6 →
      ∃ c : Fin (m + 1), t ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1)) ∧
    (∀ (c : Fin (m + 1)) (x y z : ℝ),
      x ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      y ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      B.eval 0 x < 6 → B.eval 0 y < 6 → x ≤ z → z ≤ y → B.eval 0 z < 6) ∧
    (∀ (c : Fin (m + 1)) (x z : ℝ),
      x ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      B.eval 0 x < 6 → x < z → 6 ≤ B.eval 0 z → (6 * c.1 : ℝ) < z) ∧
    (∀ (c : Fin (m + 1)) (y z : ℝ),
      y ∈ Set.Ioo ((6 * c.1 : ℝ) - 1) ((6 * c.1 : ℝ) + 1) →
      B.eval 0 y < 6 → z < y → 6 ≤ B.eval 0 z → z < (6 * c.1 : ℝ)) := by
  intro B m
  have hm6 : 0 < 6 * m := by omega
  have hB0v : ∀ k : Fin (6 * m + 1),
      B.vertex 0 k = if k.1 % 6 = 0 then (3 : ℝ) else 9 := fun k => by
    simp [B, hardMesh1DB, height1DB]
  have hleft_dec : ∀ (c : Fin (m + 1)) {x z : ℝ},
      (6 * c.1 : ℝ) - 1 ≤ x → x ≤ z → z ≤ (6 * c.1 : ℝ) → B.eval 0 z ≤ B.eval 0 x := by
    intro c x z hx hxz hz
    by_cases hc : 0 < c.1
    · have hk : 6 * c.1 - 1 < 6 * m := by omega
      have hcast : ((6 * c.1 - 1 : ℕ) : ℝ) = (6 * c.1 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hcast1 : ((6 * c.1 - 1 : ℕ) : ℝ) + 1 = (6 * c.1 : ℝ) := by linarith
      rw [show (0 : ℝ) = ((0 : Fin (4 * φ.distinctVars.length + 1 + 1)) : ℝ) from by simp,
        quadMesh_eval_vert_edge hk B 0 (by linarith) (by linarith),
        quadMesh_eval_vert_edge hk B 0 (by linarith) (by linarith),
        hB0v, hB0v]
      have hm1 : (6 * c.1 - 1) % 6 ≠ 0 := by omega
      have hm2 : (6 * c.1 - 1 + 1) % 6 = 0 := by omega
      simp only [hm1, hm2, ↓reduceIte]; nlinarith
    · have hc0 : c.1 = 0 := by omega
      have hclamp : ∀ w : ℝ, w ≤ 0 → B.eval 0 w = 3 := by
        intro w hw
        rw [B.eval_eq_pwlEval_t, pwlEval_clamp]
        have hmin : min ((6 * m : ℕ) : ℝ) w = w := min_eq_right (hw.trans (Nat.cast_nonneg _))
        have hmax : max (0 : ℝ) w = 0 := max_eq_left hw
        rw [hmin, hmax, ← B.eval_eq_pwlEval_t]
        simpa [hB0v 0] using B.eval_grid 0 0
      rw [hc0] at hz; simp only [Nat.cast_zero, mul_zero] at hz
      rw [hclamp z hz, hclamp x (hxz.trans hz)]
  have hright_inc : ∀ (c : Fin (m + 1)) {z y : ℝ},
      (6 * c.1 : ℝ) ≤ z → z ≤ y → y ≤ (6 * c.1 : ℝ) + 1 → B.eval 0 z ≤ B.eval 0 y := by
    intro c z y hz hzy hy
    by_cases hc : c.1 < m
    · have hk : 6 * c.1 < 6 * m := by omega
      have hcast : ((6 * c.1 : ℕ) : ℝ) = (6 * c.1 : ℝ) := by push_cast; rfl
      rw [show (0 : ℝ) = ((0 : Fin (4 * φ.distinctVars.length + 1 + 1)) : ℝ) from by simp,
        quadMesh_eval_vert_edge hk B 0 (by linarith) (by linarith),
        quadMesh_eval_vert_edge hk B 0 (by linarith) (by linarith),
        hB0v, hB0v]
      have hm1 : (6 * c.1) % 6 = 0 := by omega
      have hm2 : (6 * c.1 + 1) % 6 ≠ 0 := by omega
      simp only [hm1, hm2, ↓reduceIte]; nlinarith
    · have hcm : c.1 = m := by omega
      have hclamp : ∀ w : ℝ, ((6 * m : ℕ) : ℝ) ≤ w → B.eval 0 w = 3 := by
        intro w hw
        rw [B.eval_eq_pwlEval_t, pwlEval_clamp]
        have hmin : min ((6 * m : ℕ) : ℝ) w = ((6 * m : ℕ) : ℝ) := min_eq_left hw
        have hmax : max (0 : ℝ) ((6 * m : ℕ) : ℝ) = ((6 * m : ℕ) : ℝ) :=
          max_eq_right (Nat.cast_nonneg _)
        rw [hmin, hmax, ← B.eval_eq_pwlEval_t]
        have heq := B.eval_grid 0 ⟨6 * m, Nat.lt_succ_self _⟩
        have hm0 : (6 * m) % 6 = 0 := by omega
        simpa [hB0v, hm0] using heq
      have hzm : ((6 * m : ℕ) : ℝ) ≤ z := by push_cast [← hcm]; exact hz
      rw [hclamp z hzm, hclamp y (hzm.trans hzy)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht hlt
    obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hm6 ht
    rw [show (0 : ℝ) = ((0 : Fin (4 * φ.distinctVars.length + 1 + 1)) : ℝ) from by simp,
      quadMesh_eval_vert_edge hk B 0 hk0 hk1, hB0v, hB0v] at hlt
    have hm6k : k % 6 < 6 := Nat.mod_lt k (by omega)
    interval_cases hmod : k % 6
    · -- `k = 6c`
      let c : Fin (m + 1) := ⟨k / 6, by omega⟩
      have hkeq : (k : ℝ) = (6 * c.1 : ℝ) := by
        have : k = 6 * c.1 := by dsimp only [c]; omega
        exact_mod_cast this
      have hm1 : (k + 1) % 6 ≠ 0 := by omega
      simp only [hm1, ↓reduceIte] at hlt
      refine ⟨c, by linarith, by linarith⟩
    · exfalso
      have hm1 : (k + 1) % 6 ≠ 0 := by omega
      simp only [hm1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hlt; linarith
    · exfalso
      have hm1 : (k + 1) % 6 ≠ 0 := by omega
      simp only [hm1, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hlt; linarith
    · exfalso
      have hm1 : (k + 1) % 6 ≠ 0 := by omega
      simp only [hm1, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte] at hlt; linarith
    · exfalso
      have hm1 : (k + 1) % 6 ≠ 0 := by omega
      simp only [hm1, show (4 : ℕ) ≠ 0 by omega, ↓reduceIte] at hlt; linarith
    · -- `k = 6c + 5` → clause `c + 1`!
      let c : Fin (m + 1) := ⟨k / 6 + 1, by omega⟩
      have hkeq : (k : ℝ) + 1 = (6 * c.1 : ℝ) := by
        have : k + 1 = 6 * c.1 := by dsimp only [c]; omega
        have : ((k + 1 : ℕ) : ℝ) = (6 * c.1 : ℝ) := by exact_mod_cast this
        push_cast at this; exact this
      have hm1 : (k + 1) % 6 = 0 := by omega
      simp only [hm1, show (5 : ℕ) ≠ 0 by omega, ↓reduceIte] at hlt
      refine ⟨c, by linarith, by linarith⟩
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

/-- **Core forbidden-ridge upper bound** (shared by 1D and 2D NO proofs!): if clause `c < φ.length`
has `r`-th literal `(v, pol)` (`r < 3`, `v = φ.distinctVars[i]`), then on the entire rectangle
`[4i+1, 4i+3] × [6c+2r, 6c+2r+2]` (if `pol = true`, forbidding `F_i`) or
`[4i+3, 4i+5] × [6c+2r, 6c+2r+2]` (if `pol = false`, forbidding `T_i`), `(hardMesh1DB φ).eval ≤ 5`!
-/
theorem hardMesh1DB_forbid_le_five (φ : CNF ℕ) {i c r : ℕ}
    (hi : i < φ.distinctVars.length) (hc : c < φ.length) (hr : r < 3)
    {pol : Bool}
    (hlit : (φ.getD c []).getD r (0, false) = (φ.distinctVars.getD i 0, pol))
    {q t : ℝ} (ht0 : ((6 * c + 2 * r : ℕ) : ℝ) ≤ t) (ht1 : t ≤ ((6 * c + 2 * r + 2 : ℕ) : ℝ))
    (hq : if pol then q ∈ Set.Icc ((4 * i + 1 : ℕ) : ℝ) ((4 * i + 3 : ℕ) : ℝ)
          else q ∈ Set.Icc ((4 * i + 3 : ℕ) : ℝ) ((4 * i + 5 : ℕ) : ℝ)) :
    (hardMesh1DB φ).eval q t ≤ 5 := by
  let B := hardMesh1DB φ
  let n := φ.distinctVars.length
  let m := φ.length
  -- First pick which of the two `t`-cells `[6c+2r, 6c+2r+1]` or `[6c+2r+1, 6c+2r+2]` contains `t`
  have ht_cell : ∃ k : ℕ, k < 6 * m ∧ (k = 6 * c + 2 * r ∨ k = 6 * c + 2 * r + 1) ∧
      (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 := by
    by_cases hmid : t ≤ ((6 * c + 2 * r + 1 : ℕ) : ℝ)
    · exact ⟨6 * c + 2 * r, by omega, Or.inl rfl, ht0, by push_cast at hmid ⊢; exact hmid⟩
    · refine ⟨6 * c + 2 * r + 1, by omega, Or.inr rfl, by linarith, ?_⟩
      push_cast at ht1 ⊢; linarith
  obtain ⟨k, hk, hk_eq, htk0, htk1⟩ := ht_cell
  -- On every grid row `k' ∈ {6c+2r, 6c+2r+1, 6c+2r+2}`, every vertex in the ridge's two adjacent
  -- columns has height `≤ 5`!
  have hv_le : ∀ (qIdx : Fin (4 * n + 1 + 1)) (kIdx : Fin (6 * m + 1)),
      (kIdx.1 = 6 * c + 2 * r ∨ kIdx.1 = 6 * c + 2 * r + 1 ∨ kIdx.1 = 6 * c + 2 * r + 2) →
      (if pol then 4 * i + 1 ≤ qIdx.1 ∧ qIdx.1 ≤ 4 * i + 3
       else 4 * i + 3 ≤ qIdx.1 ∧ qIdx.1 ≤ 4 * i + 5) →
      B.vertex qIdx kIdx ≤ 5 := by
    intro qIdx kIdx hkIdx hqIdx
    change (height1DB φ qIdx.1 kIdx.1 : ℝ) ≤ 5
    suffices height1DB φ qIdx.1 kIdx.1 ≤ 5 by exact_mod_cast this
    unfold height1DB
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at hqIdx
      have hqne : qIdx.1 ≠ 0 := by omega
      simp only [hqne, ↓reduceIte]
      have hqcases : qIdx.1 = 4 * i + 3 ∨ qIdx.1 = 4 * i + 4 ∨ qIdx.1 = 4 * i + 5 := by omega
      rcases hqcases with hq3 | hq4 | hq5
      · have hmod : (qIdx.1 - 1) % 4 = 2 := by omega
        simp [hmod]
      · have hmod : (qIdx.1 - 1) % 4 = 3 := by omega
        have hdiv : (qIdx.1 - 1) / 4 = i := by omega
        simp only [hmod, hdiv]
        rcases hkIdx with h0 | h1 | h2
        · have hev : kIdx.1 % 2 = 0 := by omega
          simp [hev]
        · have hodd : kIdx.1 % 2 ≠ 0 := by omega
          have hdv : kIdx.1 / 6 = c := by omega
          have hrm : (kIdx.1 % 6) / 2 = r := by omega
          rw [hdv, hrm, hlit]; simp [hodd]
        · have hev : kIdx.1 % 2 = 0 := by omega
          simp [hev]
      · have hmod : (qIdx.1 - 1) % 4 = 0 := by omega
        simp [hmod]
    · simp only [↓reduceIte] at hqIdx
      have hqne : qIdx.1 ≠ 0 := by omega
      simp only [hqne, ↓reduceIte]
      have hqcases : qIdx.1 = 4 * i + 1 ∨ qIdx.1 = 4 * i + 2 ∨ qIdx.1 = 4 * i + 3 := by omega
      rcases hqcases with hq1 | hq2 | hq3
      · have hmod : (qIdx.1 - 1) % 4 = 0 := by omega
        simp [hmod]
      · have hmod : (qIdx.1 - 1) % 4 = 1 := by omega
        have hdiv : (qIdx.1 - 1) / 4 = i := by omega
        simp only [hmod, hdiv]
        rcases hkIdx with h0 | h1 | h2
        · have hev : kIdx.1 % 2 = 0 := by omega
          simp [hev]
        · have hodd : kIdx.1 % 2 ≠ 0 := by omega
          have hdv : kIdx.1 / 6 = c := by omega
          have hrm : (kIdx.1 % 6) / 2 = r := by omega
          rw [hdv, hrm, hlit]; simp [hodd]
        · have hev : kIdx.1 % 2 = 0 := by omega
          simp [hev]
      · have hmod : (qIdx.1 - 1) % 4 = 2 := by omega
        simp [hmod]
  -- Pick which of the two `q`-cells contains `q` and apply `quadMesh_eval_cell_bounds`
  cases pol
  · simp only [Bool.false_eq_true, ↓reduceIte] at hq
    have hq_cell : ∃ j : ℕ, j < 4 * n + 1 ∧ (j = 4 * i + 3 ∨ j = 4 * i + 4) ∧
        (j : ℝ) ≤ q ∧ q ≤ (j : ℝ) + 1 := by
      by_cases hmid : q ≤ ((4 * i + 4 : ℕ) : ℝ)
      · exact ⟨4 * i + 3, by omega, Or.inl rfl, hq.1, by push_cast at hmid ⊢; linarith⟩
      · exact ⟨4 * i + 4, by omega, Or.inr rfl, by linarith, by push_cast at hq ⊢; linarith [hq.2]⟩
    obtain ⟨j, hj, hj_eq, hqj0, hqj1⟩ := hq_cell
    exact (quadMesh_eval_cell_bounds hj hk B hqj0 hqj1 htk0 htk1
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j + 1, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j + 1, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩).2
  · simp only [↓reduceIte] at hq
    have hq_cell : ∃ j : ℕ, j < 4 * n + 1 ∧ (j = 4 * i + 1 ∨ j = 4 * i + 2) ∧
        (j : ℝ) ≤ q ∧ q ≤ (j : ℝ) + 1 := by
      by_cases hmid : q ≤ ((4 * i + 2 : ℕ) : ℝ)
      · exact ⟨4 * i + 1, by omega, Or.inl rfl, hq.1, by push_cast at hmid ⊢; linarith⟩
      · exact ⟨4 * i + 2, by omega, Or.inr rfl, by linarith, by push_cast at hq ⊢; linarith [hq.2]⟩
    obtain ⟨j, hj, hj_eq, hqj0, hqj1⟩ := hq_cell
    exact (quadMesh_eval_cell_bounds hj hk B hqj0 hqj1 htk0 htk1
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j + 1, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩
      ⟨Nat.cast_nonneg _,
        hv_le ⟨j + 1, by omega⟩ ⟨k + 1, by omega⟩ (by dsimp only; omega) (by simp; omega)⟩).2

/-! ### Lemma `thm:fd3`: Unsatisfiable 3-CNF Implies Fréchet Distance `≥ 3` -/

/-- Helper: on a connected interval `[0, T]`, a continuous real function `f` that starts inside
`(lo, hi)` and never takes values `lo` or `hi` stays inside `(lo, hi)` everywhere. -/
theorem stays_in_Ioo_of_ne {T : ℕ} {f : ParamIcc T → ℝ} (hf : Continuous f) {lo hi : ℝ}
    (h0 : f (paramZero T) ∈ Set.Ioo lo hi) (hne_lo : ∀ t, f t ≠ lo) (hne_hi : ∀ t, f t ≠ hi) :
    ∀ t : ParamIcc T, f t ∈ Set.Ioo lo hi := by
  intro t
  let g : ℝ → ℝ := fun x => f (clampParam T x)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) t.1) :=
    (hf.comp (continuous_clampParam T)).continuousOn
  have hg0 : g 0 = f (paramZero T) := by
    dsimp only [g]
    have h : clampParam T 0 = paramZero T := by rw [← paramZero_val T, clampParam_eq]
    rw [h]
  have hgt : g t.1 = f t := by dsimp only [g]; rw [clampParam_eq]
  constructor
  · by_contra hle; push Not at hle
    have hlt : f t < lo := lt_of_le_of_ne hle (hne_lo t)
    have hmem : lo ∈ Set.Icc (g t.1) (g 0) := by rw [hgt, hg0]; exact ⟨hlt.le, h0.1.le⟩
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' t.2.1 hg_cont hmem
    have hxT : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1, hx.2.trans t.2.2⟩
    have : f ⟨x, hxT⟩ = lo := by simpa only [g, clampParam_eq (⟨x, hxT⟩ : ParamIcc T)] using hgx
    exact hne_lo ⟨x, hxT⟩ this
  · by_contra hge; push Not at hge
    have hgt' : hi < f t := lt_of_le_of_ne hge (hne_hi t).symm
    have hmem : hi ∈ Set.Icc (g 0) (g t.1) := by rw [hg0, hgt]; exact ⟨h0.2.le, hgt'.le⟩
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc t.2.1 hg_cont hmem
    have hxT : x ∈ Set.Icc (0 : ℝ) T := ⟨hx.1, hx.2.trans t.2.2⟩
    have : f ⟨x, hxT⟩ = hi := by simpa only [g, clampParam_eq (⟨x, hxT⟩ : ParamIcc T)] using hgx
    exact hne_hi ⟨x, hxT⟩ this

/-- Shared variable-locking lemma (reused in both 1D and 2D NO proofs!): if a continuous map
`μ : OrientPreservingMatching (4n + 1) (4n + 1) (4m) (6m)` satisfies the 1st-coordinate distance
bound `|(hardMesh1DA φ).eval p t - (hardMesh1DB φ).eval (μ(p, t)).1 (μ(p, t)).2| < 3` everywhere,
then there is a truth assignment `σ : ℕ → Bool` such that for every variable `i < n` and EVERY
timestamp `t ∈ [0, 4m]`, `(μ(4i + 3, t)).1` stays strictly inside `(4i + 1, 4i + 3)` when
`σ (vs[i]) = false`, and strictly inside `(4i + 3, 4i + 5)` when `σ (vs[i]) = true`. -/
theorem orient_var_band_lock (φ : CNF ℕ) (hne : φ ≠ [])
    (μ : OrientPreservingMatching (4 * φ.distinctVars.length + 1) (4 * φ.distinctVars.length + 1)
      (4 * φ.length) (6 * φ.length))
    (hpt : ∀ (p : ParamIcc (4 * φ.distinctVars.length + 1)) (t : ParamIcc (4 * φ.length)),
      |(hardMesh1DA φ).eval p.1 t.1 -
        (hardMesh1DB φ).eval (μ.toHomeomorph (p, t)).1.1 (μ.toHomeomorph (p, t)).2.1| < 3) :
    ∃ σ : ℕ → Bool, ∀ (i : Fin φ.distinctVars.length) (t : ParamIcc (4 * φ.length)),
      let pX : ParamIcc (4 * φ.distinctVars.length + 1) :=
        ⟨((4 * i.1 + 3 : ℕ) : ℝ), Nat.cast_nonneg _, by exact_mod_cast (show 4 * i.1 + 3 ≤
          4 * φ.distinctVars.length + 1 by omega)⟩
      let q := (μ.toHomeomorph (pX, t)).1.1
      if σ (φ.distinctVars.getD i.1 0) then
        q ∈ Set.Ioo ((4 * i.1 + 3 : ℕ) : ℝ) ((4 * i.1 + 5 : ℕ) : ℝ)
      else
        q ∈ Set.Ioo ((4 * i.1 + 1 : ℕ) : ℝ) ((4 * i.1 + 3 : ℕ) : ℝ) := by
  let n := φ.distinctVars.length
  let m := φ.length
  let A := hardMesh1DA φ
  let B := hardMesh1DB φ
  have hbot_t : ∀ p, (μ.toHomeomorph (p, paramZero (4 * m))).2.1 = 0 := fun p => by
    rw [μ.map_bottom, paramZero_val]
  have hA_V0 : ∀ j : Fin (n + 1), A.eval ((4 * j.1 + 1 : ℕ) : ℝ) 0 = 0 := fun j => by
    have h := A.eval_grid ⟨4 * j.1 + 1, by omega⟩ 0
    have hne0 : 4 * j.1 + 1 ≠ 0 := by omega
    have hmod : (4 * j.1 + 1 - 1) % 4 = 0 := by omega
    simpa [A, hardMesh1DA, height1DA, hne0, hmod] using h
  have hA_X_ge6 : ∀ (i : Fin n) (t : ParamIcc (4 * m)),
      6 ≤ A.eval ((4 * i.1 + 3 : ℕ) : ℝ) t.1 := by
    intro i t
    have hm : 0 < m := List.length_pos_iff.mpr hne
    have hT1 : 0 < 4 * m := by omega
    obtain ⟨k, hk, hk0, hk1⟩ := exists_unit_cell hT1 t.2
    rw [quadMesh_eval_vert_edge hk A ⟨4 * i.1 + 3, by omega⟩ hk0 hk1]
    have hv : ∀ k' : Fin (4 * m + 1), 6 ≤ A.vertex ⟨4 * i.1 + 3, by omega⟩ k' := fun k' => by
      change (6 : ℝ) ≤ (height1DA (4 * i.1 + 3) k'.1 : ℝ)
      unfold height1DA
      have hne0 : 4 * i.1 + 3 ≠ 0 := by omega
      have hmod : (4 * i.1 + 3 - 1) % 4 = 2 := by omega
      simp only [hne0, ↓reduceIte, hmod]
      split_ifs <;> norm_num
    have h1 := hv ⟨k, by omega⟩
    have h2 := hv ⟨k + 1, by omega⟩
    nlinarith
  -- Step 1: On the bottom edge `t = 0`, apply `interleave_blocks` to lock every `X_i` into
  -- `(4i + 1, 4i + 5) \ {4i + 3}`!
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (6 * m) := ⟨le_rfl, by positivity⟩
  obtain ⟨hcov, hord, hleft, hright⟩ := hardMesh1DB_sublevel_three φ h0_mem
  let pV : Fin (n + 1) → ParamIcc (4 * n + 1) := fun j =>
    ⟨((4 * j.1 + 1 : ℕ) : ℝ), Nat.cast_nonneg _, by exact_mod_cast (show 4 * j.1 + 1 ≤
      4 * n + 1 by omega)⟩
  let pX : Fin n → ParamIcc (4 * n + 1) := fun i =>
    ⟨((4 * i.1 + 3 : ℕ) : ℝ), Nat.cast_nonneg _, by exact_mod_cast (show 4 * i.1 + 3 ≤
      4 * n + 1 by omega)⟩
  let a : Fin (n + 1) → ℝ := fun j => (μ.toHomeomorph (pV j, paramZero (4 * m))).1.1
  let b : Fin n → ℝ := fun i => (μ.toHomeomorph (pX i, paramZero (4 * m))).1.1
  have hga : ∀ j : Fin (n + 1), B.eval (a j) 0 < 3 := fun j => by
    have h := hpt (pV j) (paramZero (4 * m))
    rw [paramZero_val, hbot_t, hA_V0 j] at h
    exact (abs_lt.mp h).1 |> fun h1 => by linarith
  have hgb : ∀ i : Fin n, 3 < B.eval (b i) 0 := fun i => by
    have h := hpt (pX i) (paramZero (4 * m))
    rw [hbot_t] at h
    have hge := hA_X_ge6 i (paramZero (4 * m))
    rw [paramZero_val] at h hge
    have h2 := (abs_lt.mp h).2
    linarith
  have hab : ∀ i : Fin n, a i.castSucc < b i ∧ b i < a i.succ := fun i =>
    ⟨μ.strictMono_bottom (show (pV i.castSucc).1 < (pX i).1 by
        dsimp only [pV, pX, Fin.val_castSucc]
        exact_mod_cast (show 4 * i.1 + 1 < 4 * i.1 + 3 by omega)),
     μ.strictMono_bottom (show (pX i).1 < (pV i.succ).1 by
        dsimp only [pV, pX, Fin.val_succ]
        exact_mod_cast (show 4 * i.1 + 3 < 4 * (i.1 + 1) + 1 by omega))⟩
  have hsep : ∀ j₁ j₂ : Fin (n + 1), j₁ < j₂ →
      ∀ x ∈ Set.Ioo ((4 * j₁.1 : ℕ) : ℝ) ((4 * j₁.1 + 2 : ℕ) : ℝ),
      ∀ y ∈ Set.Ioo ((4 * j₂.1 : ℕ) : ℝ) ((4 * j₂.1 + 2 : ℕ) : ℝ), x < y := by
    intro j₁ j₂ hj x hx y hy
    have hle : ((4 * j₁.1 + 2 : ℕ) : ℝ) ≤ ((4 * j₂.1 : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * j₁.1 + 2 ≤ 4 * j₂.1 by omega)
    linarith [hx.2, hy.1]
  have ha_in : ∀ j : Fin (n + 1),
      a j ∈ Set.Ioo ((4 * j.1 : ℕ) : ℝ) ((4 * j.1 + 2 : ℕ) : ℝ) :=
    interleave_blocks hcov hsep hord (fun j => (μ.toHomeomorph (pV j, paramZero (4 * m))).1.2)
      hga (fun i => (hgb i).le) hab
  have hb_band : ∀ i : Fin n,
      ((4 * i.1 + 1 : ℕ) : ℝ) < b i ∧ b i < ((4 * i.1 + 5 : ℕ) : ℝ) ∧
      b i ≠ ((4 * i.1 + 3 : ℕ) : ℝ) := by
    intro i
    have h1 := hleft i.castSucc (a i.castSucc) (b i) (ha_in i.castSucc) (hga i.castSucc)
      (hab i).1 (hgb i).le
    have h2 := hright i.succ (a i.succ) (b i) (ha_in i.succ) (hga i.succ) (hab i).2 (hgb i).le
    have hne3 : b i ≠ ((4 * i.1 + 3 : ℕ) : ℝ) := by
      intro heq
      have hB3 := (hardMesh1DB_col_bounds φ h0_mem).2.2.2.1 i
      have hgi := hgb i; rw [heq, hB3] at hgi; linarith
    have hsucc : 4 * i.succ.1 + 1 = 4 * i.1 + 5 := by simp [Fin.val_succ]; omega
    rw [hsucc] at h2
    exact ⟨h1, h2, hne3⟩
  -- Step 2: For every `i < n`, `t ↦ (μ(pX i, t)).1` stays in `(4i+1, 4i+3)` or `(4i+3, 4i+5)`!
  have hstay : ∀ i : Fin n,
      (∀ t : ParamIcc (4 * m), (μ.toHomeomorph (pX i, t)).1.1 ∈
        Set.Ioo ((4 * i.1 + 3 : ℕ) : ℝ) ((4 * i.1 + 5 : ℕ) : ℝ)) ∨
      (∀ t : ParamIcc (4 * m), (μ.toHomeomorph (pX i, t)).1.1 ∈
        Set.Ioo ((4 * i.1 + 1 : ℕ) : ℝ) ((4 * i.1 + 3 : ℕ) : ℝ)) := by
    intro i
    have hf_cont : Continuous (fun t : ParamIcc (4 * m) => (μ.toHomeomorph (pX i, t)).1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp
        (μ.toHomeomorph.continuous.comp (continuous_const.prodMk continuous_id)))
    have hne_bar : ∀ (t : ParamIcc (4 * m)),
        (μ.toHomeomorph (pX i, t)).1.1 ≠ ((4 * i.1 + 1 : ℕ) : ℝ) ∧
        (μ.toHomeomorph (pX i, t)).1.1 ≠ ((4 * i.1 + 3 : ℕ) : ℝ) ∧
        (μ.toHomeomorph (pX i, t)).1.1 ≠ ((4 * i.1 + 5 : ℕ) : ℝ) := by
      intro t
      have h := hpt (pX i) t
      have hge := hA_X_ge6 i t
      have hBgt : 3 < B.eval (μ.toHomeomorph (pX i, t)).1.1 (μ.toHomeomorph (pX i, t)).2.1 := by
        linarith [(abs_lt.mp h).2]
      have htB : (μ.toHomeomorph (pX i, t)).2.1 ∈ Set.Icc (0 : ℝ) (6 * m) := by
        simpa using (μ.toHomeomorph (pX i, t)).2.2
      obtain ⟨_, hBV, _, hBR, _⟩ := hardMesh1DB_col_bounds φ htB
      refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
      · rw [heq, hBV ⟨i.1, by omega⟩] at hBgt; linarith
      · rw [heq, hBR i] at hBgt; linarith
      · have h5 : 4 * (i.1 + 1) + 1 = 4 * i.1 + 5 := by omega
        have hV := hBV ⟨i.1 + 1, by omega⟩
        rw [h5] at hV; rw [heq, hV] at hBgt; linarith
    rcases lt_or_gt_of_ne (hb_band i).2.2 with hlt3 | hgt3
    · right
      exact stays_in_Ioo_of_ne hf_cont ⟨(hb_band i).1, hlt3⟩
        (fun t => (hne_bar t).1) (fun t => (hne_bar t).2.1)
    · left
      exact stays_in_Ioo_of_ne hf_cont ⟨hgt3, (hb_band i).2.1⟩
        (fun t => (hne_bar t).2.1) (fun t => (hne_bar t).2.2)
  -- Step 3: Build `σ : ℕ → Bool` on `φ.distinctVars` (which is `Nodup`!)
  let σ : ℕ → Bool := fun v =>
    let idx := φ.distinctVars.idxOf v
    if h : idx < n then
      @decide (((4 * idx + 3 : ℕ) : ℝ) < b ⟨idx, h⟩) (Classical.propDecidable _)
    else false
  refine ⟨σ, fun i t => ?_⟩
  have hnodup := CNF.nodup_distinctVars φ
  have hget : φ.distinctVars.getD i.1 0 = φ.distinctVars[i.1]'i.2 := by
    simp [List.getD_eq_getElem?_getD, i.2]
  have hidx : φ.distinctVars.idxOf (φ.distinctVars.getD i.1 0) = i.1 := by
    rw [hget, List.Nodup.idxOf_getElem hnodup i.1 i.2]
  have hσ_eq : σ (φ.distinctVars.getD i.1 0) =
      @decide (((4 * i.1 + 3 : ℕ) : ℝ) < b i) (Classical.propDecidable _) := by
    dsimp only [σ]; rw [hidx, dite_eq_left i.2]
  dsimp only
  rw [hσ_eq]
  rcases hstay i with hT | hF
  · have hgt : ((4 * i.1 + 3 : ℕ) : ℝ) < b i := (hT (paramZero (4 * m))).1
    simp only [decide_eq_true hgt, ↓reduceIte]
    exact hT t
  · have hlt : b i < ((4 * i.1 + 3 : ℕ) : ℝ) := (hF (paramZero (4 * m))).2
    have hnot : ¬(((4 * i.1 + 3 : ℕ) : ℝ) < b i) := not_lt.mpr hlt.le
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
    exact hF t

/-! ### Semantic API, Gadget Bounds, and Polynomial-Time Computability -/

theorem hardMesh1DA_vertex (φ : CNF ℕ) (i : Fin (4 * φ.distinctVars.length + 1 + 1))
    (k : Fin (4 * φ.length + 1)) :
    (hardMesh1DA φ).vertex i k = (height1DA i.1 k.1 : ℝ) := by rfl

theorem hardMesh1DB_vertex (φ : CNF ℕ) (j : Fin (4 * φ.distinctVars.length + 1 + 1))
    (l : Fin (6 * φ.length + 1)) :
    (hardMesh1DB φ).vertex j l = (height1DB φ j.1 l.1 : ℝ) := by rfl

theorem hardMesh1DA_eval_grid (φ : CNF ℕ) (i : Fin (4 * φ.distinctVars.length + 1 + 1))
    (k : Fin (4 * φ.length + 1)) :
    (hardMesh1DA φ).eval (i : ℝ) (k : ℝ) = (height1DA i.1 k.1 : ℝ) :=
  (hardMesh1DA φ).eval_grid i k

theorem hardMesh1DB_eval_grid (φ : CNF ℕ) (j : Fin (4 * φ.distinctVars.length + 1 + 1))
    (l : Fin (6 * φ.length + 1)) :
    (hardMesh1DB φ).eval (j : ℝ) (l : ℝ) = (height1DB φ j.1 l.1 : ℝ) :=
  (hardMesh1DB φ).eval_grid j l

theorem height1DA_zero (t : ℕ) : height1DA 0 t = if t % 4 = 0 then 3 else 9 := by
  unfold height1DA; simp

theorem height1DA_valley {p : ℕ} (hp : p ≠ 0) (hm : (p - 1) % 4 = 0) (t : ℕ) :
    height1DA p t = 0 := by
  unfold height1DA; simp [hp, hm]

theorem height1DA_shoulder {p : ℕ} (hp : p ≠ 0) (hm : (p - 1) % 4 = 1 ∨ (p - 1) % 4 = 3) (t : ℕ) :
    height1DA p t = 5 := by
  unfold height1DA; simp only [hp, ↓reduceIte]; rcases hm with h | h <;> simp [h]

theorem height1DA_ridge {p : ℕ} (hp : p ≠ 0) (hm : (p - 1) % 4 = 2) (t : ℕ) :
    height1DA p t = if t % 4 = 2 then 9 else 6 := by
  unfold height1DA; simp [hp, hm]

theorem height1DB_zero (φ : CNF ℕ) (t : ℕ) : height1DB φ 0 t = if t % 6 = 0 then 3 else 9 := by
  unfold height1DB; simp

theorem height1DB_valley (φ : CNF ℕ) {q : ℕ} (hq : q ≠ 0) (hm : (q - 1) % 4 = 0) (t : ℕ) :
    height1DB φ q t = 0 := by
  unfold height1DB; simp [hq, hm]

theorem height1DB_band_bounds (φ : CNF ℕ) {q : ℕ} (hq : q ≠ 0)
    (hm : (q - 1) % 4 = 1 ∨ (q - 1) % 4 = 2 ∨ (q - 1) % 4 = 3) (t : ℕ) :
    3 ≤ height1DB φ q t ∧ height1DB φ q t ≤ 7 := by
  unfold height1DB; simp only [hq, ↓reduceIte]
  rcases hm with h | h | h
  · simp only [h]; split_ifs <;> omega
  · simp [h]
  · simp only [h]; split_ifs <;> omega

theorem height1DB_ridge_bounds (φ : CNF ℕ) {q : ℕ} (hq : q ≠ 0)
    (hm : (q - 1) % 4 = 1 ∨ (q - 1) % 4 = 3) (t : ℕ) :
    5 ≤ height1DB φ q t ∧ height1DB φ q t ≤ 7 := by
  unfold height1DB; simp only [hq, ↓reduceIte]
  rcases hm with h | h <;> (simp only [h]; split_ifs <;> omega)

theorem height1DB_ridge_peak (φ : CNF ℕ) {q t : ℕ} (hq : q ≠ 0) (hodd : t % 2 ≠ 0)
    (hm : (q - 1) % 4 = 1 ∨ (q - 1) % 4 = 3)
    (hne : (φ.getD (t / 6) []).getD ((t % 6) / 2) (0, false) ≠
      (φ.distinctVars.getD ((q - 1) / 4) 0, decide ((q - 1) % 4 = 1))) :
    height1DB φ q t = 7 := by
  unfold height1DB; simp only [hq, ↓reduceIte]
  rcases hm with h | h
  · simp only [h, hodd, ↓reduceIte, decide_true] at hne ⊢
    rw [beq_eq_false_iff_ne.mpr hne]; rfl
  · simp only [h, hodd, ↓reduceIte, show (3 : ℕ) ≠ 1 by omega, decide_false] at hne ⊢
    rw [beq_eq_false_iff_ne.mpr hne]; rfl

theorem gridA1D_col_length (φ : CNF ℕ) (col : List ℕ) (hcol : col ∈ gridA1D φ) :
    col.length = 4 * φ.length + 1 := by
  unfold gridA1D at hcol; dsimp only at hcol
  rcases List.mem_append.mp hcol with h1 | h2
  · rcases List.mem_cons.mp h1 with rfl | h1'
    · exact colA0_length φ.length
    · rcases List.mem_cons.mp h1' with rfl | hnil
      · simp
      · cases hnil
  · obtain ⟨_, _, hmem⟩ := List.mem_flatMap.mp h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · simp
    · exact colAX_length φ.length
    · simp
    · simp

theorem gridB1D_col_length (φ : CNF ℕ) (col : List ℕ) (hcol : col ∈ gridB1D φ) :
    col.length = 6 * φ.length + 1 := by
  unfold gridB1D at hcol; dsimp only at hcol
  rcases List.mem_append.mp hcol with h1 | h2
  · rcases List.mem_cons.mp h1 with rfl | h1'
    · exact colB0_length φ.length
    · rcases List.mem_cons.mp h1' with rfl | hnil
      · simp
      · cases hnil
  · obtain ⟨v, _, hmem⟩ := List.mem_flatMap.mp h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact colBRidge_length φ v true
    · simp
    · exact colBRidge_length φ v false
    · simp

theorem gridA1D_ne_nil (φ : CNF ℕ) : gridA1D φ ≠ [] := by
  intro h; have := gridA1D_length φ; rw [h] at this; simp at this

theorem gridB1D_ne_nil (φ : CNF ℕ) : gridB1D φ ≠ [] := by
  intro h; have := gridB1D_length φ; rw [h] at this; simp at this

theorem mem_yes_asyncConstGap15 (p : MeshGrid1D × MeshGrid1D) :
    p ∈ asyncConstGap15.yes ↔ meshPairAsyncConstDist p ≤ 2 :=
  PromiseProblem.mem_yes_gapMin

theorem mem_no_asyncConstGap15 (p : MeshGrid1D × MeshGrid1D) :
    p ∈ asyncConstGap15.no ↔ 3 ≤ meshPairAsyncConstDist p :=
  PromiseProblem.mem_no_gapMin_of_lt (by norm_num : (2 : ℝ) < 3)

theorem mem_yes_asyncDynGap15 (p : MeshGrid1D × MeshGrid1D) :
    p ∈ asyncDynGap15.yes ↔ meshPairAsyncDynDist p ≤ 2 :=
  PromiseProblem.mem_yes_gapMin

theorem mem_no_asyncDynGap15 (p : MeshGrid1D × MeshGrid1D) :
    p ∈ asyncDynGap15.no ↔ 3 ≤ meshPairAsyncDynDist p :=
  PromiseProblem.mem_no_gapMin_of_lt (by norm_num : (2 : ℝ) < 3)

theorem reduce1D_of_not_exactThree {φ : CNF ℕ} (h : (φ.all fun c => c.length == 3) = false) :
    reduce1D φ = unsatGadget1D := by
  unfold reduce1D; simp [h]

theorem reduce1D_of_empty {φ : CNF ℕ} (h3 : (φ.all fun c => c.length == 3) = true)
    (he : φ.isEmpty = true) : reduce1D φ = satGadget1D := by
  unfold reduce1D; simp [h3, he]

theorem reduce1D_of_nonempty {φ : CNF ℕ} (h3 : (φ.all fun c => c.length == 3) = true)
    (he : φ.isEmpty = false) : reduce1D φ = (gridA1D φ, gridB1D φ) := by
  unfold reduce1D; simp [h3, he]

theorem meshPairAsyncConstDist_satGadget1D : meshPairAsyncConstDist satGadget1D ≤ 2 := by
  unfold meshPairAsyncConstDist satGadget1D
  refine (asyncConstFrechetDist_le _ _ ⟨MonoHomeomorph.refl _, MonoHomeomorph.refl _⟩).trans ?_
  refine (matchingCost_le_iff _ _
    (((MonoHomeomorph.refl _).continuous_apply.comp continuous_fst).prodMk
      ((MonoHomeomorph.refl _).continuous_apply.comp continuous_snd))).mpr fun ⟨p, t⟩ => ?_
  have hzero : ∀ {P T : ℕ} (M : QuadMesh P T ℝ),
      (∀ i k, M.vertex i k = 0) → ∀ x y, M.eval x y = 0 := by
    intro P T M hM x y; rw [M.eval_eq_pwlEval_x]
    have h1 : ‖pwlEval P (fun i => pwlEval T (fun j => M.vertex i j) y) x‖ ≤ 0 :=
      norm_pwlEval_le (fun i => norm_pwlEval_le (fun j => by simp [hM i j]) y) x
    exact norm_le_zero_iff.mp h1
  have hv : ∀ i k, (gridToQuadMesh1D [[0, 0], [0, 0]]).vertex i k = 0 := fun i k => by
    fin_cases i <;> fin_cases k <;> simp [gridToQuadMesh1D]
  dsimp only
  rw [hzero _ hv, hzero _ hv, sub_self, norm_zero]; norm_num

theorem meshPairAsyncDynDist_satGadget1D : meshPairAsyncDynDist satGadget1D ≤ 2 := by
  have hneM : Nonempty (AsyncConstMatching ((satGadget1D.1).length - 1)
      ((satGadget1D.2).length - 1) (((satGadget1D.1).headD []).length - 1)
      (((satGadget1D.2).headD []).length - 1)) :=
    ⟨⟨MonoHomeomorph.refl _, MonoHomeomorph.refl _⟩⟩
  exact (asyncDynFrechetDist_le_asyncConst hneM _ _).trans meshPairAsyncConstDist_satGadget1D

theorem meshPairAsyncDynDist_unsatGadget1D : 3 ≤ meshPairAsyncDynDist unsatGadget1D := by
  unfold meshPairAsyncDynDist unsatGadget1D
  have hneM : Nonempty (AsyncDynMatching 1 1 1 1) :=
    ⟨AsyncDynMatching.ofAsyncConst ⟨MonoHomeomorph.refl 1, MonoHomeomorph.refl 1⟩⟩
  refine le_asyncDynFrechetDist hneM _ _ fun μ => ?_
  let μO := OrientPreservingMatching.ofAsyncDyn μ
  have hfun : (fun x => (μ.posFamily.pos x.1 x.2, μ.time.apply x.2)) = (⇑μO.toHomeomorph) :=
    funext fun x => (OrientPreservingMatching.ofAsyncDyn_apply μ x).symm
  have h0 := norm_sub_le_matchingCost (gridToQuadMesh1D [[0, 0], [0, 0]])
    (gridToQuadMesh1D [[3, 3], [3, 3]]) (hfun ▸ μO.toHomeomorph.continuous)
    (paramZero 1, paramZero 1)
  rw [hfun] at h0
  have hleft : (μO.toHomeomorph (paramZero 1, paramZero 1)).1 = paramZero 1 := μO.map_left _
  have hbot : (μO.toHomeomorph (paramZero 1, paramZero 1)).2 = paramZero 1 := μO.map_bottom _
  rw [OrientPreservingMatching.ofAsyncDyn_apply μ (paramZero 1, paramZero 1)] at hleft hbot
  dsimp only at hleft hbot h0 ⊢
  rw [hleft, hbot, paramZero_val] at h0
  have hA0 : (gridToQuadMesh1D [[0, 0], [0, 0]]).eval 0 0 = 0 := by
    simpa [gridToQuadMesh1D] using (gridToQuadMesh1D [[0, 0], [0, 0]]).eval_grid 0 0
  have hB0 : (gridToQuadMesh1D [[3, 3], [3, 3]]).eval 0 0 = 3 := by
    simpa [gridToQuadMesh1D] using (gridToQuadMesh1D [[3, 3], [3, 3]]).eval_grid 0 0
  rw [hA0, hB0] at h0
  rw [hfun]
  simpa [Real.norm_eq_abs] using h0

theorem meshPairAsyncConstDist_unsatGadget1D :
    3 ≤ meshPairAsyncConstDist unsatGadget1D := by
  have hneM : Nonempty (AsyncConstMatching ((unsatGadget1D.1).length - 1)
      ((unsatGadget1D.2).length - 1) (((unsatGadget1D.1).headD []).length - 1)
      (((unsatGadget1D.2).headD []).length - 1)) :=
    ⟨⟨MonoHomeomorph.refl _, MonoHomeomorph.refl _⟩⟩
  exact meshPairAsyncDynDist_unsatGadget1D.trans (asyncDynFrechetDist_le_asyncConst hneM _ _)

/-- `colA0` is computable in polynomial time from a unary length. -/
@[fun_prop]
theorem computableInPolyTime_colA0 :
    ComputableInPolyTime colA0 encUnary (encList encNat) := by
  unfold colA0; fun_prop

/-- `colAX` is computable in polynomial time from a unary length. -/
@[fun_prop]
theorem computableInPolyTime_colAX :
    ComputableInPolyTime colAX encUnary (encList encNat) := by
  unfold colAX; fun_prop

/-- `colB0` is computable in polynomial time from a unary length. -/
@[fun_prop]
theorem computableInPolyTime_colB0 :
    ComputableInPolyTime colB0 encUnary (encList encNat) := by
  unfold colB0; fun_prop

/-- `colBRidge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_colBRidge (b : Bool) :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => colBRidge p.1 p.2 b)
      (encPair encCNF encNat) (encList encNat) := by
  unfold colBRidge; fun_prop

/-- `gridA1D` is computable in polynomial time from `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_gridA1D :
    ComputableInPolyTime gridA1D encCNF (encList (encList encNat)) := by
  unfold gridA1D; fun_prop

/-- `gridB1D` is computable in polynomial time from `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_gridB1D :
    ComputableInPolyTime gridB1D encCNF (encList (encList encNat)) := by
  unfold gridB1D; fun_prop

/-- The reduction `reduce1D : CNF ℕ → MeshGrid1D × MeshGrid1D` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reduce1D :
    ComputableInPolyTime reduce1D encCNF encMeshPair1D := by
  unfold reduce1D encMeshPair1D; fun_prop

end Papers.arxiv_1507_03819
