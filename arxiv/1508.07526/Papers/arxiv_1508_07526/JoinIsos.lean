module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofei Zhou, "Some New Methods for
   Constructing 4-critical Planar Graphs", arXiv:1508.07526, https://arxiv.org/abs/1508.07526.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1508_07526.Defs
public import Papers.arxiv_1508_07526.JoinQuotients

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Symmetry and Bridge Isomorphisms for Graph Constructions

Cyclic shift isomorphism for `ringJoinCycle`, canonical 3-component bridge isomorphism between
`ringJoin3` and `ringJoinCycle (n := 3)`, and commutativity isomorphisms for `joinG3` and
`joinG4`.
-/

public section

namespace Papers.arxiv_1508_07526

open SimpleGraph

/-! ### 1. Cyclic Shift Isomorphism for `ringJoinCycle` -/

section RingJoinCycle

variable {n : ℕ} [NeZero n] {V : Fin n → Type*}

private lemma ringJoinCycleIn_shift_compat
    (p₁ p₃ : ∀ i : Fin n, V i) (i j : Fin n) :
    ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) (i - j)
        (cast (congrArg V (sub_add_cancel i j).symm) (p₃ i)) =
      ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) (i + 1 - j)
        (cast (congrArg V (sub_add_cancel (i + 1) j).symm) (p₁ (i + 1))) := by
  have h1 : ∀ a c (ha : a + j = c),
      ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) a
          (cast (congrArg V ha.symm) (p₃ c)) =
        ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) a (p₃ (a + j)) := by
    intro a c ha; subst ha; rfl
  have h2 : ∀ b c (hb : b + j = c),
      ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) b
          (cast (congrArg V hb.symm) (p₁ c)) =
        ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) b (p₁ (b + j)) := by
    intro b c hb; subst hb; rfl
  rw [h1 (i - j) i (sub_add_cancel i j), h2 (i + 1 - j) (i + 1) (sub_add_cancel (i + 1) j)]
  have hlink := ringJoinCycleIn_end_eq (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) (i - j)
  have hsub : i - j + 1 = i + 1 - j := by abel
  have hgen : ∀ a b (hab : a = b),
      ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) a (p₁ (a + j)) =
        ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) b (p₁ (b + j)) := by
    intro a b hab; subst hab; rfl
  exact hlink.trans (hgen _ _ hsub)

private lemma ringJoinCycleIn_cast_sub_add
    (p₁ p₃ : ∀ i : Fin n, V i) (i j : Fin n) (a : V i) :
    ringJoinCycleIn p₁ p₃ (i - j + j) (cast (congrArg V (sub_add_cancel i j).symm) a) =
      ringJoinCycleIn p₁ p₃ i a := by
  have hgen : ∀ k (hk : k = i) (b : V i),
      ringJoinCycleIn p₁ p₃ k (cast (congrArg V hk.symm) b) =
        ringJoinCycleIn p₁ p₃ i b := by
    intro k hk b; subst hk; rfl
  exact hgen _ (sub_add_cancel i j) a

private lemma ringJoinCycleIn_cast_add_sub
    (p₁ p₃ : ∀ i : Fin n, V i) (i j : Fin n) (a : V (i + j)) :
    ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) (i + j - j)
        (cast (congrArg V (sub_add_cancel (i + j) j).symm) a) =
      ringJoinCycleIn (fun k ↦ p₁ (k + j)) (fun k ↦ p₃ (k + j)) i a := by
  have hgen : ∀ k (hk : k = i) (hkk : k + j = i + j) (b : V (i + j)),
      ringJoinCycleIn (fun t ↦ p₁ (t + j)) (fun t ↦ p₃ (t + j)) k
          (cast (congrArg V hkk.symm) b) =
        ringJoinCycleIn (fun t ↦ p₁ (t + j)) (fun t ↦ p₃ (t + j)) i b := by
    intro k hk hkk b; subst hk; rfl
  exact hgen _ (add_sub_cancel_right i j) (sub_add_cancel (i + j) j) a

private lemma cast_deleteEdges_adj {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (p₂ p₃ : ∀ i : Fin n, V i)
    {k i : Fin n} (hk : k = i) {a b : V i}
    (hab : ((G i).deleteEdges {s(p₂ i, p₃ i)}).Adj a b) :
    ((G k).deleteEdges {s(p₂ k, p₃ k)}).Adj
      (cast (congrArg V hk.symm) a) (cast (congrArg V hk.symm) b) := by
  subst hk; exact hab

private lemma cast_fin_apply {n : ℕ} {V : Fin n → Type*} {a b : Fin n} (h : a = b)
    (f : ∀ k : Fin n, V k) : cast (congrArg V h) (f a) = f b := by
  subst h; rfl

/-- Cyclic shift isomorphism for `ringJoinCycle` along `i ↦ i + j`. -/
def ringJoinCycleIsoRotate (G : ∀ i : Fin n, SimpleGraph (V i))
    (p₁ p₂ p₃ : ∀ i : Fin n, V i) (j : Fin n) :
    ringJoinCycle G p₁ p₂ p₃ ≃g
      ringJoinCycle (fun i ↦ G (i + j)) (fun i ↦ p₁ (i + j))
        (fun i ↦ p₂ (i + j)) (fun i ↦ p₃ (i + j)) := by
  let fwd : RingJoinCycleVertex p₁ p₃ →
      RingJoinCycleVertex (fun i ↦ p₁ (i + j)) (fun i ↦ p₃ (i + j)) :=
    ringJoinCycleLift
      (fun i x ↦ ringJoinCycleIn _ _ (i - j) (cast (congrArg V (sub_add_cancel i j).symm) x))
      (ringJoinCycleCenter _ _) fun i ↦ ringJoinCycleIn_shift_compat p₁ p₃ i j
  let bwd : RingJoinCycleVertex (fun i ↦ p₁ (i + j)) (fun i ↦ p₃ (i + j)) →
      RingJoinCycleVertex p₁ p₃ :=
    ringJoinCycleLift (fun i x ↦ ringJoinCycleIn p₁ p₃ (i + j) x)
      (ringJoinCycleCenter p₁ p₃) fun i ↦ by
        rw [add_right_comm i 1 j]
        exact ringJoinCycleIn_end_eq p₁ p₃ (i + j)
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    induction x using Quotient.inductionOn with | _ x =>
    rcases x with _ | ⟨i, a⟩
    · rfl
    · change bwd (fwd (ringJoinCycleIn p₁ p₃ i a)) = ringJoinCycleIn p₁ p₃ i a
      simp only [fwd, bwd, ringJoinCycleLift_in]
      exact ringJoinCycleIn_cast_sub_add p₁ p₃ i j a
  have hright : Function.RightInverse bwd fwd := by
    intro x
    induction x using Quotient.inductionOn with | _ x =>
    rcases x with _ | ⟨i, a⟩
    · rfl
    · change fwd (bwd (ringJoinCycleIn _ _ i a)) = ringJoinCycleIn _ _ i a
      simp only [fwd, bwd, ringJoinCycleLift_in]
      exact ringJoinCycleIn_cast_add_sub p₁ p₃ i j a
  let e : RingJoinCycleVertex p₁ p₃ ≃
      RingJoinCycleVertex (fun i ↦ p₁ (i + j)) (fun i ↦ p₃ (i + j)) :=
    ⟨fwd, bwd, hleft, hright⟩
  refine ⟨e, ?_⟩
  intro x y
  simp only [ringJoinCycle_adj_iff, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨i, a, b, hab, heq⟩ | ⟨i, heq⟩)
    · left
      refine ⟨i + j, a, b, hab, ?_⟩
      have hsym := congrArg (Sym2.map bwd) heq
      simpa [e, bwd, hleft x, hleft y] using hsym
    · right
      refine ⟨i + j, ?_⟩
      have hsym := congrArg (Sym2.map bwd) heq
      simpa [e, bwd, hleft x, hleft y] using hsym
  · rintro (⟨i, a, b, hab, heq⟩ | ⟨i, heq⟩)
    · left
      refine ⟨i - j, cast (congrArg V (sub_add_cancel i j).symm) a,
        cast (congrArg V (sub_add_cancel i j).symm) b,
        cast_deleteEdges_adj G p₂ p₃ (sub_add_cancel i j) hab, ?_⟩
      have hsym := congrArg (Sym2.map fwd) heq
      simpa [e, fwd] using hsym
    · right
      refine ⟨i - j, ?_⟩
      have hsym := congrArg (Sym2.map fwd) heq
      have h1 : cast (congrArg V (sub_add_cancel i j).symm) (p₂ i) = p₂ (i - j + j) :=
        cast_fin_apply (sub_add_cancel i j).symm p₂
      simpa [e, fwd, h1] using hsym

end RingJoinCycle

/-! ### 2. Bridge between `ringJoin3` and `ringJoinCycle 3` -/

section RingJoin3Bridge

universe u₁ u₂ u₃

/-- Family of `ULift`ed vertex types on `Fin 3` corresponding to `(V₁, V₂, V₃)`. -/
abbrev ringJoin3Fam (V₁ : Type u₁) (V₂ : Type u₂) (V₃ : Type u₃) :
    Fin 3 → Type (max u₁ u₂ u₃)
  | ⟨0, _⟩ => ULift.{max u₂ u₃, u₁} V₁
  | ⟨1, _⟩ => ULift.{max u₁ u₃, u₂} V₂
  | ⟨2, _⟩ => ULift.{max u₁ u₂, u₃} V₃

/-- Family of simple graphs on `ringJoin3Fam` corresponding to `(G₁, G₂, G₃)`. -/
@[expose] def ringJoin3GraphFam {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) :
    ∀ i : Fin 3, SimpleGraph (ringJoin3Fam V₁ V₂ V₃ i)
  | ⟨0, _⟩ => SimpleGraph.comap ULift.down G₁
  | ⟨1, _⟩ => SimpleGraph.comap ULift.down G₂
  | ⟨2, _⟩ => SimpleGraph.comap ULift.down G₃

/-- Family of path vertices `i ↦ x_i` on `ringJoin3Fam`. -/
@[expose] def ringJoin3PointFam {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (x₁ : V₁) (x₂ : V₂) (x₃ : V₃) :
    ∀ i : Fin 3, ringJoin3Fam V₁ V₂ V₃ i
  | ⟨0, _⟩ => ULift.up x₁
  | ⟨1, _⟩ => ULift.up x₂
  | ⟨2, _⟩ => ULift.up x₃

@[simp]
theorem ringJoin3GraphFam_zero {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) :
    ringJoin3GraphFam G₁ G₂ G₃ 0 = SimpleGraph.comap ULift.down G₁ := rfl

@[simp]
theorem ringJoin3GraphFam_one {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) :
    ringJoin3GraphFam G₁ G₂ G₃ 1 = SimpleGraph.comap ULift.down G₂ := rfl

@[simp]
theorem ringJoin3GraphFam_two {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) :
    ringJoin3GraphFam G₁ G₂ G₃ 2 = SimpleGraph.comap ULift.down G₃ := rfl

@[simp]
theorem ringJoin3PointFam_zero {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (x₁ : V₁) (x₂ : V₂) (x₃ : V₃) :
    ringJoin3PointFam x₁ x₂ x₃ 0 = ULift.up x₁ := rfl

@[simp]
theorem ringJoin3PointFam_one {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (x₁ : V₁) (x₂ : V₂) (x₃ : V₃) :
    ringJoin3PointFam x₁ x₂ x₃ 1 = ULift.up x₂ := rfl

@[simp]
theorem ringJoin3PointFam_two {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (x₁ : V₁) (x₂ : V₂) (x₃ : V₃) :
    ringJoin3PointFam x₁ x₂ x₃ 2 = ULift.up x₃ := rfl

private lemma comap_ulift_deleteEdges_adj {V : Type*} (G : SimpleGraph V) (p q a b : V) :
    ((SimpleGraph.comap ULift.down G).deleteEdges {s(ULift.up p, ULift.up q)}).Adj
        (ULift.up a) (ULift.up b) ↔
      (G.deleteEdges {s(p, q)}).Adj a b := by
  simp only [deleteEdges_adj, comap_adj, Set.mem_singleton_iff, Sym2.eq_iff, ULift.ext_iff]

/-- Canonical graph isomorphism `ringJoin3 G₁ G₂ G₃ ... ≃g ringJoinCycle (n := 3) ...`. -/
def ringJoin3IsoRingJoinCycle3 {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (w₁ w₂ w₃ : V₃) :
    ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ ≃g
      ringJoinCycle (ringJoin3GraphFam G₁ G₂ G₃)
        (ringJoin3PointFam u₁ v₁ w₁) (ringJoin3PointFam u₂ v₂ w₂)
        (ringJoin3PointFam u₃ v₃ w₃) := by
  let p₁ := ringJoin3PointFam u₁ v₁ w₁
  let p₂ := ringJoin3PointFam u₂ v₂ w₂
  let p₃ := ringJoin3PointFam u₃ v₃ w₃
  let fwd : RingJoin3Vertex u₁ u₃ v₁ v₃ w₁ w₃ → RingJoinCycleVertex p₁ p₃ :=
    ringJoin3Lift
      (fun a ↦ ringJoinCycleIn p₁ p₃ 0 (ULift.up a))
      (fun b ↦ ringJoinCycleIn p₁ p₃ 1 (ULift.up b))
      (fun c ↦ ringJoinCycleIn p₁ p₃ 2 (ULift.up c))
      (ringJoinCycleCenter p₁ p₃)
      (ringJoinCycleIn_end_eq p₁ p₃ 2).symm
      (ringJoinCycleIn_end_eq p₁ p₃ 0)
      (ringJoinCycleIn_end_eq p₁ p₃ 1)
  let bwdFun : ∀ i : Fin 3, ringJoin3Fam V₁ V₂ V₃ i → RingJoin3Vertex u₁ u₃ v₁ v₃ w₁ w₃
    | ⟨0, _⟩, a => ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃ a.down
    | ⟨1, _⟩, b => ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃ b.down
    | ⟨2, _⟩, c => ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃ c.down
  let bwd : RingJoinCycleVertex p₁ p₃ → RingJoin3Vertex u₁ u₃ v₁ v₃ w₁ w₃ :=
    ringJoinCycleLift bwdFun (ringJoin3Center u₁ u₃ v₁ v₃ w₁ w₃) fun i ↦ by
      fin_cases i
      · exact ringJoin3In₁_snd_eq_in₂ u₁ u₃ v₁ v₃ w₁ w₃
      · exact ringJoin3In₂_snd_eq_in₃ u₁ u₃ v₁ v₃ w₁ w₃
      · exact (ringJoin3In₁_fst_eq_in₃ u₁ u₃ v₁ v₃ w₁ w₃).symm
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    induction x using Quotient.inductionOn with | _ x =>
    rcases x with _ | (a | (b | c)) <;> rfl
  have hright : Function.RightInverse bwd fwd := by
    intro x
    induction x using Quotient.inductionOn with | _ x =>
    rcases x with _ | ⟨i, a⟩
    · rfl
    · fin_cases i <;> rfl
  let e : RingJoin3Vertex u₁ u₃ v₁ v₃ w₁ w₃ ≃ RingJoinCycleVertex p₁ p₃ :=
    ⟨fwd, bwd, hleft, hright⟩
  refine ⟨e, ?_⟩
  intro x y
  simp only [ringJoin3_adj_iff, ringJoinCycle_adj_iff, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨i, a, b, hab, heq⟩ | ⟨i, heq⟩)
    · have hsym := congrArg (Sym2.map bwd) heq
      simp only [Sym2.map_mk] at hsym
      change _ = s(bwd (fwd x), bwd (fwd y)) at hsym
      rw [hleft x, hleft y] at hsym
      fin_cases i <;> rcases a with ⟨a⟩ <;> rcases b with ⟨b⟩
      · dsimp only [ringJoin3GraphFam, ringJoin3PointFam] at hab
        rw [comap_ulift_deleteEdges_adj] at hab
        exact Or.inl ⟨a, b, hab, hsym⟩
      · dsimp only [ringJoin3GraphFam, ringJoin3PointFam] at hab
        rw [comap_ulift_deleteEdges_adj] at hab
        exact Or.inr (Or.inl ⟨a, b, hab, hsym⟩)
      · dsimp only [ringJoin3GraphFam, ringJoin3PointFam] at hab
        rw [comap_ulift_deleteEdges_adj] at hab
        exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, hsym⟩))
    · have hsym := (congrArg (Sym2.map bwd) heq).symm
      simp only [Sym2.map_mk] at hsym
      change s(bwd (fwd x), bwd (fwd y)) = _ at hsym
      rw [hleft x, hleft y] at hsym
      fin_cases i
      · exact Or.inr (Or.inr (Or.inr (Or.inl hsym)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsym))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsym))))
  · rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | heq | heq | heq)
    · refine Or.inl ⟨0, ULift.up a, ULift.up b, ?_, congrArg (Sym2.map fwd) heq⟩
      rwa [ringJoin3GraphFam_zero, ringJoin3PointFam_zero, comap_ulift_deleteEdges_adj]
    · refine Or.inl ⟨1, ULift.up a, ULift.up b, ?_, congrArg (Sym2.map fwd) heq⟩
      rwa [ringJoin3GraphFam_one, ringJoin3PointFam_one, comap_ulift_deleteEdges_adj]
    · refine Or.inl ⟨2, ULift.up a, ULift.up b, ?_, congrArg (Sym2.map fwd) heq⟩
      rwa [ringJoin3GraphFam_two, ringJoin3PointFam_two, comap_ulift_deleteEdges_adj]
    · exact Or.inr ⟨0, (congrArg (Sym2.map fwd) heq).symm⟩
    · exact Or.inr ⟨1, (congrArg (Sym2.map fwd) heq).symm⟩
    · exact Or.inr ⟨2, (congrArg (Sym2.map fwd) heq).symm⟩

end RingJoin3Bridge

/-! ### 3. Symmetry Isomorphisms for `joinG3` and `joinG4` -/

section JoinGComm

variable {V₁ V₂ : Type*}

/-- Symmetry isomorphism swapping `G₁` and `G₂` in `joinG3`. -/
def joinG3CommIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) :
    joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ ≃g joinG3 G₂ G₁ v₁ v₂ v₃ u₁ u₂ u₃ := by
  let fwd : JoinG3Vertex u₁ v₁ → JoinG3Vertex v₁ u₁ :=
    joinG3Lift (joinG3Inr v₁ u₁) (joinG3Inl v₁ u₁) (joinG3Center v₁ u₁)
      (joinG3Inl_base_eq v₁ u₁).symm
  let bwd : JoinG3Vertex v₁ u₁ → JoinG3Vertex u₁ v₁ :=
    joinG3Lift (joinG3Inr u₁ v₁) (joinG3Inl u₁ v₁) (joinG3Center u₁ v₁)
      (joinG3Inl_base_eq u₁ v₁).symm
  have hleft : Function.LeftInverse bwd fwd := fun x ↦ by
    induction x using Quotient.inductionOn with | _ x =>
    rcases x with _ | (a | b) <;> rfl
  have hright : Function.RightInverse bwd fwd := fun x ↦ by
    induction x using Quotient.inductionOn with | _ x =>
    rcases x with _ | (a | b) <;> rfl
  let e : JoinG3Vertex u₁ v₁ ≃ JoinG3Vertex v₁ u₁ := ⟨fwd, bwd, hleft, hright⟩
  refine ⟨e, ?_⟩
  intro x y
  simp only [joinG3_adj_iff, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | heq | heq | heq | heq)
    · right; left; exact ⟨a, b, hab, by
        simpa [e, bwd, hleft x, hleft y] using congrArg (Sym2.map bwd) heq⟩
    · left; exact ⟨a, b, hab, by
        simpa [e, bwd, hleft x, hleft y] using congrArg (Sym2.map bwd) heq⟩
    · right; right; left
      simpa [e, bwd, joinG3Inl_base_eq, hleft x, hleft y] using congrArg (Sym2.map bwd) heq
    · right; right; right; right; left
      simpa [e, bwd, hleft x, hleft y] using congrArg (Sym2.map bwd) heq
    · right; right; right; left
      simpa [e, bwd, hleft x, hleft y] using congrArg (Sym2.map bwd) heq
    · right; right; right; right; right
      simpa [e, bwd, Sym2.eq_swap, hleft x, hleft y] using congrArg (Sym2.map bwd) heq
  · rintro (⟨a, b, hab, heq⟩ | ⟨a, b, hab, heq⟩ | heq | heq | heq | heq)
    · right; left; exact ⟨a, b, hab, by simpa [e, fwd] using congrArg (Sym2.map fwd) heq⟩
    · left; exact ⟨a, b, hab, by simpa [e, fwd] using congrArg (Sym2.map fwd) heq⟩
    · right; right; left
      simpa [e, fwd, joinG3Inl_base_eq] using congrArg (Sym2.map fwd) heq
    · right; right; right; right; left
      simpa [e, fwd] using congrArg (Sym2.map fwd) heq
    · right; right; right; left
      simpa [e, fwd] using congrArg (Sym2.map fwd) heq
    · right; right; right; right; right
      simpa [e, fwd, Sym2.eq_swap] using congrArg (Sym2.map fwd) heq

/-- Symmetry isomorphism swapping `G₁` and `G₂` in `joinG4`. -/
def joinG4CommIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) :
    joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃ ≃g joinG4 G₂ G₁ v₁ v₂ v₃ u₁ u₂ u₃ where
  toEquiv := Equiv.sumComm V₁ V₂
  map_rel_iff' := by
    intro x y
    rcases x with a | b <;> rcases y with a' | b' <;> simp only [Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr, joinG4_adj_inl_inl, joinG4_adj_inr_inr, joinG4_adj_inl_inr]
    · simp only [SimpleGraph.adj_comm, joinG4_adj_inl_inr]
      tauto
    · simp only [SimpleGraph.adj_comm, joinG4_adj_inl_inr]
      tauto

end JoinGComm

end Papers.arxiv_1508_07526

end
