module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Faben and Mark Jerrum, "The Complexity
   of Parity Graph Homomorphism: An Initial Investigation", toc-v011a002, DOI:
   https://doi.org/10.4086/toc.2015.v011a002. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v011a002.Defs
public import Papers.toc_v011a002.ReductionSystem
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Rooted Graphs, Gadget Algebra, and Orbit Implementability (Sections 4.1–4.2)

This module formalizes Sections 4.1 and 4.2 of Faben–Jerrum (2015):
* **Lemma 4.5**: finite rooted graphs without order-`p` rooted automorphisms are determined up to
  rooted isomorphism by their rooted mod-`p` Lovász vectors.
* **Lemma 4.6**: for any finite involution-free graph `H` and vertices `x, y` in different orbits
  of `Aut(H)`, there is a finite rooted graph `(Γ, γ)` distinguishing `(H, x)` and `(H, y)` mod 2.
* **Definitions 4.8–4.13 & Lemmas 4.11, 4.14–4.17**: gadget vectors `v_H(Γ) ∈ (V(H) → ZMod 2)`,
  root identification `Γ · Q`, closure of implementable vectors under `+` and `*`, finite
  Stone–Weierstrass over `GF(2)`, and implementability of every orbit characteristic vector.
-/

public section

namespace Papers.toc_v011a002

open LoopedGraph
open scoped BigOperators

/-! ### Section 4.1: Rooted Lovász vectors and Lemma 4.5 -/

/-- Rooted homomorphism count is invariant under rooted isomorphism. -/
theorem rootedHomCount_congr {V V' W W' : Type*}
    {G : RootedLoopedGraph V} {G' : RootedLoopedGraph V'}
    {H : RootedLoopedGraph W} {H' : RootedLoopedGraph W'}
    (eG : RootedIso G G') (eH : RootedIso H H') :
    rootedHomCount G H = rootedHomCount G' H' := by
  rw [rootedHomCount_eq_card, rootedHomCount_eq_card]
  refine Nat.card_congr
    { toFun := fun f =>
        { toHom := (eH.toIso.toHom.comp f.toHom).comp eG.symm.toIso.toHom
          map_root' := by
            change eH (f (eG.symm G'.root)) = H'.root
            rw [eG.symm.map_root, f.map_root, eH.map_root] }
      invFun := fun g =>
        { toHom := (eH.symm.toIso.toHom.comp g.toHom).comp eG.toIso.toHom
          map_root' := by
            change eH.symm (g (eG G.root)) = H.root
            rw [eG.map_root, g.map_root, eH.symm.map_root] }
      left_inv := fun f => by
        ext v
        change eH.symm (eH (f (eG.symm (eG v)))) = f v
        simp
      right_inv := fun g => by
        ext v
        change eH (eH.symm (g (eG (eG.symm v)))) = g v
        simp }

/-- Injective rooted homomorphism count is invariant under rooted isomorphism. -/
theorem rootedInjCount_congr {V V' W W' : Type*}
    {G : RootedLoopedGraph V} {G' : RootedLoopedGraph V'}
    {H : RootedLoopedGraph W} {H' : RootedLoopedGraph W'}
    (eG : RootedIso G G') (eH : RootedIso H H') :
    rootedInjCount G H = rootedInjCount G' H' := by
  rw [rootedInjCount_eq_card, rootedInjCount_eq_card]
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ =>
        ⟨{ toHom := (eH.toIso.toHom.comp f.toHom).comp eG.symm.toIso.toHom
           map_root' := by
             change eH (f (eG.symm G'.root)) = H'.root
             rw [eG.symm.map_root, f.map_root, eH.map_root] },
         eH.toIso.injective.comp (hf.comp eG.symm.toIso.injective)⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨{ toHom := (eH.symm.toIso.toHom.comp g.toHom).comp eG.toIso.toHom
           map_root' := by
             change eH.symm (g (eG G.root)) = H.root
             rw [eG.map_root, g.map_root, eH.symm.map_root] },
         eH.symm.toIso.injective.comp (hg.comp eG.toIso.injective)⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (by
        ext v
        change eH.symm (eH (f (eG.symm (eG v)))) = f v
        simp)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (by
        ext v
        change eH (eH.symm (g (eG (eG.symm v)))) = g v
        simp) }

/-- Quotient of a rooted graph `(G, g)` by a partition `c : Setoid V` (Proof of Lemma 4.5). -/
@[expose]
def rootedQuotientGraph {V : Type*} (G : RootedLoopedGraph V) (c : Setoid V) :
    RootedLoopedGraph (Quotient c) where
  graph := quotientGraph G.graph c
  root := Quotient.mk c G.root

/-- The rooted quotient by `⊥` is rooted-isomorphic to `G`. -/
def rootedQuotientBotIso {V : Type*} (G : RootedLoopedGraph V) :
    RootedIso (rootedQuotientGraph G ⊥) G where
  toIso :=
    { toEquiv :=
        { toFun := Quotient.lift id (fun _ _ h => h)
          invFun := Quotient.mk ⊥
          left_inv := Quotient.ind fun _ => rfl
          right_inv := fun _ => rfl }
      map_adj_iff' := fun {x y} => by
        refine Quotient.inductionOn₂ x y fun u v => ?_
        constructor
        · intro h; exact ⟨u, v, rfl, rfl, h⟩
        · rintro ⟨u', v', hu', hv', h⟩
          have hu : u' = u := Quotient.exact hu'
          have hv : v' = v := Quotient.exact hv'
          rwa [← hu, ← hv] }
  map_root' := rfl

/-- Partition factorization of rooted homomorphisms. -/
def rootedHomEquivSigmaQuotientInjHom {V W : Type*}
    (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) :
    RootedHom G H ≃ Σ c : Setoid V, RootedInjHom (rootedQuotientGraph G c) H where
  toFun f :=
    ⟨Setoid.ker f,
      ⟨{ toHom :=
           { toFun := Quotient.lift f fun _ _ h => h
             map_adj' := by
               intro x y ⟨u, v, hu, hv, huv⟩
               rw [← hu, ← hv]
               exact f.map_adj huv }
         map_root' := f.map_root },
       by
         intro x y hxy
         refine Quotient.inductionOn₂ x y (fun u v h => ?_) hxy
         exact Quotient.sound h⟩⟩
  invFun p :=
    { toHom :=
        { toFun := fun v => p.2.1 (Quotient.mk p.1 v)
          map_adj' := fun h => p.2.1.map_adj ⟨_, _, rfl, rfl, h⟩ }
      map_root' := p.2.1.map_root }
  left_inv f := by ext v; rfl
  right_inv := by
    rintro ⟨c, ⟨g, hg⟩⟩
    dsimp only
    have hc : Setoid.ker (fun v : V => g (Quotient.mk c v)) = c := by
      ext u v
      change g (Quotient.mk c u) = g (Quotient.mk c v) ↔ c.r u v
      rw [hg.eq_iff]
      exact Quotient.eq
    have hheq : ∀ {c₁ c₂ : Setoid V} (heq : c₁ = c₂)
        (f₁ : RootedInjHom (rootedQuotientGraph G c₁) H)
        (f₂ : RootedInjHom (rootedQuotientGraph G c₂) H),
        (∀ u : V, f₁.1 (Quotient.mk c₁ u) = f₂.1 (Quotient.mk c₂ u)) → HEq f₁ f₂ := by
      rintro c₁ _ rfl f₁ f₂ h
      exact heq_of_eq (Subtype.ext (RootedHom.ext fun x => Quotient.inductionOn x h))
    exact Sigma.ext hc (hheq hc _ _ fun _ => rfl)

/-- Partition sum identity for rooted homomorphisms. -/
theorem rootedHomCount_eq_rootedInjCount_add_sum_quotient {V W : Type*} [Finite V] [Finite W]
    (G : RootedLoopedGraph V) (H : RootedLoopedGraph W)
    [Fintype (Setoid V)] [DecidableEq (Setoid V)] :
    rootedHomCount G H = rootedInjCount G H +
      ∑ c ∈ (Finset.univ : Finset (Setoid V)).erase ⊥,
        rootedInjCount (rootedQuotientGraph G c) H := by
  classical
  have : Finite (RootedHom G H) :=
    Finite.of_injective (fun f : RootedHom G H => (f : V → W)) DFunLike.coe_injective
  have : Fintype (RootedHom G H) := Fintype.ofFinite _
  have (c : Setoid V) : Finite (Quotient c) := Finite.of_surjective _ Quotient.mk_surjective
  have (c : Setoid V) : Finite (RootedInjHom (rootedQuotientGraph G c) H) :=
    Finite.of_injective (fun f : RootedInjHom (rootedQuotientGraph G c) H =>
      (f.1 : Quotient c → W)) (fun a b h => Subtype.ext (DFunLike.coe_injective h))
  have (c : Setoid V) : Fintype (RootedInjHom (rootedQuotientGraph G c) H) := Fintype.ofFinite _
  rw [rootedHomCount_eq_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (rootedHomEquivSigmaQuotientInjHom G H), Fintype.card_sigma]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⊥ : Setoid V))]
  congr 1
  · rw [← Nat.card_eq_fintype_card, ← rootedInjCount_eq_card]
    exact rootedInjCount_congr (rootedQuotientBotIso G) (RootedIso.refl H)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [rootedInjCount_eq_card, Nat.card_eq_fintype_card]

private theorem rootedInjCount_modeq_of_rootedHomCount_modeq {W W' : Type*}
    [Finite W] [Finite W'] (H : RootedLoopedGraph W) (H' : RootedLoopedGraph W') (p n : ℕ)
    (hhom : ∀ (m : ℕ), m ≤ n → ∀ (G : RootedLoopedGraph (Fin (m + 1))),
      rootedHomCount G H ≡ rootedHomCount G H' [MOD p]) :
    ∀ (m : ℕ), m ≤ n → ∀ (G : RootedLoopedGraph (Fin (m + 1))),
      rootedInjCount G H ≡ rootedInjCount G H' [MOD p] := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm G
    have : Finite (Setoid (Fin (m + 1))) :=
      Finite.of_injective (fun c : Setoid (Fin (m + 1)) => c.r) fun _ _ h =>
        Setoid.ext fun u v => by simpa using congrFun (congrFun h u) v
    have : Fintype (Setoid (Fin (m + 1))) := Fintype.ofFinite _
    have hG := hhom m hm G
    rw [rootedHomCount_eq_rootedInjCount_add_sum_quotient G H,
      rootedHomCount_eq_rootedInjCount_add_sum_quotient G H'] at hG
    have hsum : (∑ c ∈ (Finset.univ : Finset (Setoid (Fin (m + 1)))).erase ⊥,
          rootedInjCount (rootedQuotientGraph G c) H) ≡
        (∑ c ∈ (Finset.univ : Finset (Setoid (Fin (m + 1)))).erase ⊥,
          rootedInjCount (rootedQuotientGraph G c) H') [MOD p] := by
      refine nat_modEq_sum _ fun c hc => ?_
      have : Finite (Quotient c) := Finite.of_surjective _ Quotient.mk_surjective
      have : Fintype (Quotient c) := Fintype.ofFinite _
      have hne : c ≠ ⊥ := (Finset.mem_erase.mp hc).1
      have hne_q : Nonempty (Quotient c) := ⟨Quotient.mk c G.root⟩
      have hpos : 0 < Fintype.card (Quotient c) := Fintype.card_pos
      have hnotinj : ¬ Function.Injective (Quotient.mk c) := by
        intro hinj
        apply hne
        ext u v
        exact ⟨fun h => hinj (Quotient.sound h), fun h => h ▸ c.refl u⟩
      have hlt_card : Fintype.card (Quotient c) < m + 1 := by
        have hle : Fintype.card (Quotient c) ≤ m + 1 := by
          simpa only [Fintype.card_fin] using
            Fintype.card_le_of_surjective _ (Quotient.mk_surjective (s := c))
        refine lt_of_le_of_ne hle fun heq => hnotinj ?_
        exact ((Fintype.bijective_iff_surjective_and_card (Quotient.mk c)).mpr
          ⟨Quotient.mk_surjective, by simpa only [Fintype.card_fin] using heq.symm⟩).1
      let k := Fintype.card (Quotient c) - 1
      have hk_eq : k + 1 = Fintype.card (Quotient c) := by omega
      have hk_lt : k < m := by omega
      let eQ : Quotient c ≃ Fin (k + 1) :=
        (Fintype.equivFin (Quotient c)).trans (finCongr hk_eq.symm)
      let GQ : RootedLoopedGraph (Fin (k + 1)) :=
        ⟨(quotientGraph G.graph c).comap eQ.symm, eQ (Quotient.mk c G.root)⟩
      have eIso : RootedIso (rootedQuotientGraph G c) GQ :=
        { toIso :=
            { toEquiv := eQ
              map_adj_iff' := fun {u v} => by simp [GQ, rootedQuotientGraph, eQ.symm_apply_apply] }
          map_root' := rfl }
      rw [rootedInjCount_congr eIso (RootedIso.refl H),
        rootedInjCount_congr eIso (RootedIso.refl H')]
      exact ih k hk_lt (hk_lt.le.trans hm) GQ
    exact Nat.ModEq.add_right_cancel hsum hG

private def mapEdgeSet {A B : Type*} {G₁ : LoopedGraph A} {G₂ : LoopedGraph B} (h : InjHom G₁ G₂) :
    G₁.edgeSet → G₂.edgeSet := fun ⟨s, hs⟩ =>
  ⟨Sym2.map h.1 s, by
    induction s using Sym2.ind with | h a b =>
    exact (G₂.mem_edgeSet_iff).mpr (h.1.map_adj ((G₁.mem_edgeSet_iff).mp hs))⟩

private theorem mapEdgeSet_injective {A B : Type*} {G₁ : LoopedGraph A} {G₂ : LoopedGraph B}
    (h : InjHom G₁ G₂) : Function.Injective (mapEdgeSet h) := by
  rintro ⟨s₁, _⟩ ⟨s₂, _⟩ heq
  exact Subtype.ext (Sym2.map.injective h.2 (congrArg Subtype.val heq))

private theorem isRootedIso_of_rootedInjHom_both_ways {V W : Type*} [Finite V] [Finite W]
    {H : RootedLoopedGraph V} {H' : RootedLoopedGraph W}
    (f : RootedInjHom H H') (g : RootedInjHom H' H) : Nonempty (RootedIso H H') := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  have hcardV : Fintype.card V = Fintype.card W :=
    le_antisymm (Fintype.card_le_of_injective f.1 f.2) (Fintype.card_le_of_injective g.1 g.2)
  have hf_bij : Function.Bijective f.1 :=
    (Fintype.bijective_iff_injective_and_card f.1).mpr ⟨f.2, hcardV⟩
  let e : V ≃ W := Equiv.ofBijective f.1 hf_bij
  let hf_inj : InjHom H.graph H'.graph := ⟨f.1.toHom, f.2⟩
  let hg_inj : InjHom H'.graph H.graph := ⟨g.1.toHom, g.2⟩
  have hcardE : Fintype.card H.graph.edgeSet = Fintype.card H'.graph.edgeSet :=
    le_antisymm (Fintype.card_le_of_injective (mapEdgeSet hf_inj) (mapEdgeSet_injective hf_inj))
      (Fintype.card_le_of_injective (mapEdgeSet hg_inj) (mapEdgeSet_injective hg_inj))
  have hmapE_surj : Function.Surjective (mapEdgeSet hf_inj) :=
    ((Fintype.bijective_iff_injective_and_card (mapEdgeSet hf_inj)).mpr
      ⟨mapEdgeSet_injective hf_inj, hcardE⟩).2
  refine ⟨{ toIso := { toEquiv := e, map_adj_iff' := fun {u v} =>
              ⟨fun h => ?_, fun h => f.1.map_adj h⟩ }
            map_root' := f.1.map_root }⟩
  obtain ⟨⟨s, hs⟩, hse⟩ := hmapE_surj ⟨s(e u, e v), (H'.graph.mem_edgeSet_iff).mpr h⟩
  induction s using Sym2.ind with | h a b =>
  have hval : s(f.1 a, f.1 b) = s(f.1 u, f.1 v) := by
    have h := congrArg Subtype.val hse
    change s(f.1 a, f.1 b) = s(f.1 u, f.1 v) at h
    exact h
  have hab : H.graph.Adj a b := (H.graph.mem_edgeSet_iff).mp hs
  rcases Sym2.eq_iff.mp hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← f.2 ha, ← f.2 hb]; exact hab
  · rw [← f.2 ha, ← f.2 hb]; exact H.graph.symm hab

private noncomputable def rootedAutEquivRootedInjHom {V : Type*} [Fintype V]
    (H : RootedLoopedGraph V) : RootedAut H ≃ RootedInjHom H H where
  toFun σ := ⟨⟨σ.toIso.toHom, σ.map_root⟩, σ.toIso.injective⟩
  invFun f := by
    classical
    have hf_bij : Function.Bijective f.1 :=
      (Fintype.bijective_iff_injective_and_card f.1).mpr ⟨f.2, rfl⟩
    let e : V ≃ V := Equiv.ofBijective f.1 hf_bij
    let mapE : H.graph.edgeSet → H.graph.edgeSet := fun ⟨s, hs⟩ =>
      ⟨Sym2.map f.1 s, by
        induction s using Sym2.ind with | h a b =>
        exact (H.graph.mem_edgeSet_iff).mpr (f.1.map_adj ((H.graph.mem_edgeSet_iff).mp hs))⟩
    have hmapE_inj : Function.Injective mapE := fun ⟨s₁, _⟩ ⟨s₂, _⟩ h =>
      Subtype.ext (Sym2.map.injective f.2 (congrArg Subtype.val h))
    have hmapE_surj : Function.Surjective mapE :=
      ((Fintype.bijective_iff_injective_and_card mapE).mpr ⟨hmapE_inj, rfl⟩).2
    exact
      { toIso :=
          { toEquiv := e
            map_adj_iff' := fun {u v} => ⟨fun h => by
              obtain ⟨⟨s, hs⟩, hse⟩ := hmapE_surj ⟨s(e u, e v), (H.graph.mem_edgeSet_iff).mpr h⟩
              induction s using Sym2.ind with | h a b =>
              have hval : s(f.1 a, f.1 b) = s(f.1 u, f.1 v) := congrArg Subtype.val hse
              have hab : H.graph.Adj a b := (H.graph.mem_edgeSet_iff).mp hs
              rcases Sym2.eq_iff.mp hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [← f.2 ha, ← f.2 hb]; exact hab
              · rw [← f.2 ha, ← f.2 hb]; exact H.graph.symm hab,
              fun h => f.1.map_adj h⟩ }
        map_root' := f.1.map_root }
  left_inv σ := by ext v; rfl
  right_inv f := Subtype.ext (by ext v; rfl)

/-- **Lemma 4.5**: for prime `p`, two finite rooted graphs neither having a rooted automorphism of
order `p` are rooted-isomorphic if and only if they have the same rooted mod-`p` Lovász vector. -/
theorem rootedIso_iff_sameRootedModPLovaszVector {W W' : Type*} [Finite W] [Finite W']
    {p : ℕ} (hp : p.Prime) (H : RootedLoopedGraph W) (H' : RootedLoopedGraph W')
    (hH : ∀ σ : RootedAut H, orderOf σ ≠ p) (hH' : ∀ σ : RootedAut H', orderOf σ ≠ p) :
    Nonempty (RootedIso H H') ↔ SameRootedModPLovaszVector p H H' := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype W' := Fintype.ofFinite W'
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (RootedAut H) :=
    Finite.of_injective (fun f : RootedAut H => (f : W → W)) DFunLike.coe_injective
  have : Finite (RootedAut H') :=
    Finite.of_injective (fun f : RootedAut H' => (f : W' → W')) DFunLike.coe_injective
  rw [sameRootedModPLovaszVector_iff]
  constructor
  · rintro ⟨e⟩ n G
    rw [rootedHomCount_congr (RootedIso.refl G) e]
  · intro hsame
    have hposW : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨H.root⟩
    have hposW' : 0 < Fintype.card W' := Fintype.card_pos_iff.mpr ⟨H'.root⟩
    let nW := Fintype.card W - 1
    let nW' := Fintype.card W' - 1
    have hinj := rootedInjCount_modeq_of_rootedHomCount_modeq H H' p (max nW nW')
      (fun m _ G => hsame m G)
    -- First direction: `RootedInjHom H H'` is nonempty.
    let eW : W ≃ Fin (nW + 1) := (Fintype.equivFin W).trans (finCongr (by omega))
    let Hfin : RootedLoopedGraph (Fin (nW + 1)) := ⟨H.graph.comap eW.symm, eW H.root⟩
    have eHIso : RootedIso H Hfin :=
      { toIso := { toEquiv := eW, map_adj_iff' := fun {u v} => by simp [Hfin, eW.symm_apply_apply] }
        map_root' := rfl }
    have h1 := hinj nW (le_max_left _ _) Hfin
    rw [← rootedInjCount_congr eHIso (RootedIso.refl H),
      ← rootedInjCount_congr eHIso (RootedIso.refl H')] at h1
    have hself1 : rootedInjCount H H = Nat.card (RootedAut H) := by
      rw [rootedInjCount_eq_card]
      exact (Nat.card_congr (rootedAutEquivRootedInjHom H)).symm
    have hndvd1 : ¬ (p ∣ rootedInjCount H H') := by
      intro hd
      have h0 : p ∣ Nat.card (RootedAut H) :=
        hself1 ▸ Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p h0
      exact hH σ hσ
    have hne1 : Nonempty (RootedInjHom H H') := by
      have hpos : 0 < Nat.card (RootedInjHom H H') := by
        rw [← rootedInjCount_eq_card]
        exact Nat.pos_of_ne_zero fun h0 => hndvd1 (h0 ▸ dvd_zero p)
      exact (Nat.card_pos_iff.mp hpos).1
    -- Second direction: `RootedInjHom H' H` is nonempty.
    let eW' : W' ≃ Fin (nW' + 1) := (Fintype.equivFin W').trans (finCongr (by omega))
    let H'fin : RootedLoopedGraph (Fin (nW' + 1)) := ⟨H'.graph.comap eW'.symm, eW' H'.root⟩
    have eH'Iso : RootedIso H' H'fin :=
      { toIso :=
          { toEquiv := eW', map_adj_iff' := fun {u v} => by simp [H'fin, eW'.symm_apply_apply] }
        map_root' := rfl }
    have h2 := hinj nW' (le_max_right _ _) H'fin
    rw [← rootedInjCount_congr eH'Iso (RootedIso.refl H),
      ← rootedInjCount_congr eH'Iso (RootedIso.refl H')] at h2
    have hself2 : rootedInjCount H' H' = Nat.card (RootedAut H') := by
      rw [rootedInjCount_eq_card]
      exact (Nat.card_congr (rootedAutEquivRootedInjHom H')).symm
    have hndvd2 : ¬ (p ∣ rootedInjCount H' H) := by
      intro hd
      have h0 : p ∣ Nat.card (RootedAut H') :=
        hself2 ▸ Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p h0
      exact hH' σ hσ
    have hne2 : Nonempty (RootedInjHom H' H) := by
      have hpos : 0 < Nat.card (RootedInjHom H' H) := by
        rw [← rootedInjCount_eq_card]
        exact Nat.pos_of_ne_zero fun h0 => hndvd2 (h0 ▸ dvd_zero p)
      exact (Nat.card_pos_iff.mp hpos).1
    exact isRootedIso_of_rootedInjHom_both_ways hne1.some hne2.some

/-! ### Section 4.2: Building gadgets and orbit algebra -/

/-- A finite rooted gadget on `Fin (size + 1)` with root `0`. -/
@[ext]
structure FinGadget where
  /-- Number of non-root vertices. -/
  size : ℕ
  /-- The underlying looped graph on `Fin (size + 1)`. -/
  graph : LoopedGraph (Fin (size + 1))

/-- View a `FinGadget` as a `RootedLoopedGraph` rooted at `0`. -/
@[expose]
def FinGadget.toRooted (Γ : FinGadget) : RootedLoopedGraph (Fin (Γ.size + 1)) :=
  ⟨Γ.graph, 0⟩

theorem FinGadget.toRooted_graph (Γ : FinGadget) : Γ.toRooted.graph = Γ.graph := rfl

theorem FinGadget.toRooted_root (Γ : FinGadget) : Γ.toRooted.root = 0 := rfl

/-- Reindex any rooted graph on `Fin (n + 1)` to a `FinGadget` rooted at `0` by swapping `0` and
the root. -/
def finGadgetOfRooted {n : ℕ} (G : RootedLoopedGraph (Fin (n + 1))) : FinGadget where
  size := n
  graph := G.graph.comap (Equiv.swap 0 G.root)

/-- The reindexed `FinGadget` is rooted-isomorphic to the original rooted graph. -/
def finGadgetOfRootedIso {n : ℕ} (G : RootedLoopedGraph (Fin (n + 1))) :
    RootedIso (finGadgetOfRooted G).toRooted G where
  toIso :=
    { toEquiv := Equiv.swap 0 G.root
      map_adj_iff' := fun {_ _} => Iff.rfl }
  map_root' := Equiv.swap_apply_left 0 G.root

/-- The 1-vertex loopless gadget on `Fin 1`. -/
@[expose]
def unitGadget : FinGadget where
  size := 0
  graph := ⟨fun _ _ => False, fun h => h⟩

/-- Gluing two `FinGadget`s at their root `0` produces a `FinGadget` on
`Fin (Γ.size + Q.size + 1)`. -/
@[expose]
def finRootGlue (Γ Q : FinGadget) : FinGadget where
  size := Γ.size + Q.size
  graph :=
    let toVert : Fin (Γ.size + Q.size + 1) → RootGlueVertex Γ.toRooted Q.toRooted := fun i =>
      if h0 : i.1 = 0 then none
      else if h1 : i.1 ≤ Γ.size then
        some (Sum.inl ⟨⟨i.1, by omega⟩, fun heq => h0 (congrArg Fin.val heq)⟩)
      else
        some (Sum.inr ⟨⟨i.1 - Γ.size, by omega⟩, fun heq => by
          have := congrArg Fin.val heq; simp [FinGadget.toRooted] at this; omega⟩)
    (rootGlue Γ.toRooted Q.toRooted).graph.comap toVert

/-- Rooted isomorphism between `finRootGlue Γ Q` and `rootGlue Γ.toRooted Q.toRooted`. -/
def finRootGlueIso (Γ Q : FinGadget) :
    RootedIso (finRootGlue Γ Q).toRooted (rootGlue Γ.toRooted Q.toRooted) :=
  let eqv : Fin ((finRootGlue Γ Q).size + 1) ≃ RootGlueVertex Γ.toRooted Q.toRooted :=
    { toFun := fun i =>
        if h0 : i.1 = 0 then none
        else if h1 : i.1 ≤ Γ.size then
          some (Sum.inl ⟨⟨i.1, by omega⟩, fun heq => h0 (congrArg Fin.val heq)⟩)
        else
          some (Sum.inr ⟨⟨i.1 - Γ.size, by
            have hi : i.1 < Γ.size + Q.size + 1 := i.2
            omega⟩, fun heq => by
            have := congrArg Fin.val heq; simp [FinGadget.toRooted] at this; omega⟩)
      invFun := fun x =>
        match x with
        | none => 0
        | some (Sum.inl u) => ⟨u.1.1, by
            change u.1.1 < Γ.size + Q.size + 1
            have hu : u.1.1 < Γ.size + 1 := u.1.2
            omega⟩
        | some (Sum.inr w) => ⟨Γ.size + w.1.1, by
            change Γ.size + w.1.1 < Γ.size + Q.size + 1
            have hw : w.1.1 < Q.size + 1 := w.1.2
            omega⟩
      left_inv := fun i => by
        dsimp only
        have hi : i.1 < Γ.size + Q.size + 1 := i.2
        split_ifs with h0 h1
        · exact Fin.ext h0.symm
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp only; omega)
      right_inv := fun x => by
        rcases x with _ | (⟨u, hu⟩ | ⟨w, hw⟩)
        · simp
        · have hu0 : u.1 ≠ 0 := fun h => hu (Fin.ext h)
          have hule : u.1 ≤ Γ.size := Nat.lt_succ_iff.mp u.2
          simp [hu0, hule]
        · have hw0 : w.1 ≠ 0 := fun h => hw (Fin.ext h)
          simp only [show ¬(Γ.size + w.1 = 0) by omega, show ¬(Γ.size + w.1 ≤ Γ.size) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] }
  { toIso :=
      { toEquiv := eqv
        map_adj_iff' := fun {_ _} => Iff.rfl }
    map_root' := by change eqv 0 = none; simp [eqv] }

/-- **Lemma 4.6**: for any finite involution-free graph `H` and two vertices `x, y` in different
orbits of `Aut(H)`, there exists a finite rooted gadget `Γ` such that
`hom*(Γ, (H, x)) ≢ hom*(Γ, (H, y)) (mod 2)`. -/
theorem exists_distinguishing_gadget {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) {x y : W}
    (horb : ¬ ∃ σ : Aut H, σ x = y) :
    ∃ Γ : FinGadget, ¬ (rootedHomCount Γ.toRooted ⟨H, x⟩ ≡
      rootedHomCount Γ.toRooted ⟨H, y⟩ [MOD 2]) := by
  have hno_aut (z : W) : ∀ σ : RootedAut ⟨H, z⟩, orderOf σ ≠ 2 := by
    intro σ hσ
    have hinj := RootedAut.toAutHom_injective ⟨H, z⟩
    have hord : orderOf (RootedAut.toAutHom ⟨H, z⟩ σ) = 2 := by
      rw [orderOf_injective (RootedAut.toAutHom ⟨H, z⟩) hinj σ, hσ]
    exact (isReducedForm_iff 2 H).mp ((isInvolutionFree_iff_isReducedForm_two H).mp hH) _ hord
  have hnot_iso : ¬ Nonempty (RootedIso ⟨H, x⟩ ⟨H, y⟩) := fun ⟨e⟩ => horb ⟨e.toIso, e.map_root⟩
  have hdiff : ¬ SameRootedModPLovaszVector 2 ⟨H, x⟩ ⟨H, y⟩ := fun hsame =>
    hnot_iso ((rootedIso_iff_sameRootedModPLovaszVector Nat.prime_two ⟨H, x⟩ ⟨H, y⟩
      (hno_aut x) (hno_aut y)).mpr hsame)
  rw [sameRootedModPLovaszVector_iff] at hdiff
  push Not at hdiff
  obtain ⟨n, G, hne⟩ := hdiff
  refine ⟨finGadgetOfRooted G, ?_⟩
  rw [rootedHomCount_congr (finGadgetOfRootedIso G) (RootedIso.refl ⟨H, x⟩),
    rootedHomCount_congr (finGadgetOfRootedIso G) (RootedIso.refl ⟨H, y⟩)]
  exact hne

/-- The parity gadget vector `v_H(Γ) : W → ZMod 2` (Definition 4.8): entry `h` is
`hom*(Γ, (H, h)) mod 2`. -/
noncomputable def gadgetVec {V W : Type*} (H : LoopedGraph W) (Γ : RootedLoopedGraph V)
    (h : W) : ZMod 2 :=
  (rootedHomCount Γ ⟨H, h⟩ : ZMod 2)

theorem gadgetVec_apply {V W : Type*} (H : LoopedGraph W) (Γ : RootedLoopedGraph V) (h : W) :
    gadgetVec H Γ h = (rootedHomCount Γ ⟨H, h⟩ : ZMod 2) := by
  rfl

/-- Vertices in the same `Aut(H)`-orbit have equal entries in `v_H(Γ)` (remark after
Definition 4.8). -/
theorem gadgetVec_orbit_invariant {V W : Type*} (H : LoopedGraph W) (Γ : RootedLoopedGraph V)
    (σ : Aut H) (h : W) : gadgetVec H Γ (σ h) = gadgetVec H Γ h := by
  unfold gadgetVec
  congr 1
  exact (rootedHomCount_congr (RootedIso.refl Γ) ⟨σ, rfl⟩).symm

/-- Bijection between rooted homomorphisms from `Γ · Q` to `(H, h)` and pairs of rooted
homomorphisms from `Γ` and `Q` to `(H, h)`. -/
def rootedHomRootGlueEquiv {V₁ V₂ W : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (Γ : RootedLoopedGraph V₁) (Q : RootedLoopedGraph V₂) (H : LoopedGraph W) (h : W) :
    RootedHom (rootGlue Γ Q) ⟨H, h⟩ ≃ RootedHom Γ ⟨H, h⟩ × RootedHom Q ⟨H, h⟩ where
  toFun φ :=
    have hroot : φ none = h := φ.map_root
    ({ toHom :=
         { toFun := fun u =>
             if hu : u = Γ.root then h else φ (some (Sum.inl ⟨u, hu⟩))
           map_adj' := fun {u₁ u₂} hadj => by
             by_cases h1 : u₁ = Γ.root <;> by_cases h2 : u₂ = Γ.root
             · subst h1; subst h2
               simpa only [↓reduceDIte, hroot] using
                 φ.map_adj (u := none) (v := none) (Or.inl hadj)
             · subst h1
               simpa only [↓reduceDIte, h2, hroot] using
                 φ.map_adj (u := none) (v := some (Sum.inl ⟨u₂, h2⟩)) hadj
             · subst h2
               simpa only [↓reduceDIte, h1, hroot] using
                 φ.map_adj (u := some (Sum.inl ⟨u₁, h1⟩)) (v := none) hadj
             · simpa only [h1, h2, ↓reduceDIte] using
                 φ.map_adj (u := some (Sum.inl ⟨u₁, h1⟩)) (v := some (Sum.inl ⟨u₂, h2⟩)) hadj }
       map_root' := by change (if hu : Γ.root = Γ.root then h else _) = h; simp },
     { toHom :=
         { toFun := fun w =>
             if hw : w = Q.root then h else φ (some (Sum.inr ⟨w, hw⟩))
           map_adj' := fun {w₁ w₂} hadj => by
             by_cases h1 : w₁ = Q.root <;> by_cases h2 : w₂ = Q.root
             · subst h1; subst h2
               simpa only [↓reduceDIte, hroot] using
                 φ.map_adj (u := none) (v := none) (Or.inr hadj)
             · subst h1
               simpa only [↓reduceDIte, h2, hroot] using
                 φ.map_adj (u := none) (v := some (Sum.inr ⟨w₂, h2⟩)) hadj
             · subst h2
               simpa only [↓reduceDIte, h1, hroot] using
                 φ.map_adj (u := some (Sum.inr ⟨w₁, h1⟩)) (v := none) hadj
             · simpa only [h1, h2, ↓reduceDIte] using
                 φ.map_adj (u := some (Sum.inr ⟨w₁, h1⟩)) (v := some (Sum.inr ⟨w₂, h2⟩)) hadj }
       map_root' := by change (if hw : Q.root = Q.root then h else _) = h; simp })
  invFun p :=
    { toHom :=
        { toFun := fun x =>
            match x with
            | none => h
            | some (Sum.inl u) => p.1 u.1
            | some (Sum.inr w) => p.2 w.1
          map_adj' := fun {x y} hadj => by
            rcases x with _ | (u | w) <;> rcases y with _ | (u' | w')
            · rcases hadj with hΓ | hQ
              · simpa only [p.1.map_root] using p.1.map_adj hΓ
              · simpa only [p.2.map_root] using p.2.map_adj hQ
            · simpa only [p.1.map_root] using p.1.map_adj hadj
            · simpa only [p.2.map_root] using p.2.map_adj hadj
            · simpa only [p.1.map_root] using p.1.map_adj hadj
            · exact p.1.map_adj hadj
            · exact hadj.elim
            · simpa only [p.2.map_root] using p.2.map_adj hadj
            · exact hadj.elim
            · exact p.2.map_adj hadj }
      map_root' := rfl }
  left_inv φ := by
    ext x
    rcases x with _ | (⟨u, hu⟩ | ⟨w, hw⟩)
    · exact φ.map_root.symm
    · change (if hu' : u = Γ.root then h else φ (some (Sum.inl ⟨u, hu'⟩))) =
        φ (some (Sum.inl ⟨u, hu⟩))
      rw [dite_eq_right hu]
    · change (if hw' : w = Q.root then h else φ (some (Sum.inr ⟨w, hw'⟩))) =
        φ (some (Sum.inr ⟨w, hw⟩))
      rw [dite_eq_right hw]
  right_inv p := by
    refine Prod.ext (by
      ext u
      change (if hu : u = Γ.root then h else p.1 u) = p.1 u
      by_cases hu : u = Γ.root
      · rw [dite_eq_left hu, hu, p.1.map_root]
      · rw [dite_eq_right hu])
      (by
      ext w
      change (if hw : w = Q.root then h else p.2 w) = p.2 w
      by_cases hw : w = Q.root
      · rw [dite_eq_left hw, hw, p.2.map_root]
      · rw [dite_eq_right hw])

/-- Exact product formula for rooted homomorphisms on root-glued graphs. -/
theorem rootedHomCount_rootGlue {V₁ V₂ W : Type*}
    (Γ : RootedLoopedGraph V₁) (Q : RootedLoopedGraph V₂) (H : LoopedGraph W) (h : W) :
    rootedHomCount (rootGlue Γ Q) ⟨H, h⟩ =
      rootedHomCount Γ ⟨H, h⟩ * rootedHomCount Q ⟨H, h⟩ := by
  classical
  rw [rootedHomCount_eq_card, rootedHomCount_eq_card, rootedHomCount_eq_card,
    Nat.card_congr (rootedHomRootGlueEquiv Γ Q H h), Nat.card_prod]

/-- **Lemma 4.11**: `v_H(Γ · Q) = v_H(Γ) * v_H(Q)` (coordinate-wise product over `GF(2)`). -/
theorem gadgetVec_rootGlue {V₁ V₂ W : Type*}
    (Γ : RootedLoopedGraph V₁) (Q : RootedLoopedGraph V₂) (H : LoopedGraph W) :
    gadgetVec H (rootGlue Γ Q) = gadgetVec H Γ * gadgetVec H Q := by
  funext h
  simp only [gadgetVec, Pi.mul_apply, rootedHomCount_rootGlue, Nat.cast_mul]

/-- Formal `GF(2)` sum of gadget vectors `v_H(Γ₁ + ⋯ + Γᵣ)` (Definition 4.12). -/
noncomputable def gadgetSumVec {W : Type*} (H : LoopedGraph W) (Γs : List FinGadget) :
    W → ZMod 2 :=
  (Γs.map fun Γ => gadgetVec H Γ.toRooted).sum

@[simp]
theorem gadgetSumVec_nil {W : Type*} (H : LoopedGraph W) :
    gadgetSumVec H [] = 0 := by
  simp [gadgetSumVec]

@[simp]
theorem gadgetSumVec_cons {W : Type*} (H : LoopedGraph W) (Γ : FinGadget) (Γs : List FinGadget) :
    gadgetSumVec H (Γ :: Γs) = gadgetVec H Γ.toRooted + gadgetSumVec H Γs := by
  simp [gadgetSumVec]

/-- A vector `v : W → ZMod 2` is implementable for `H` if it equals `v_H(Γ₁ + ⋯ + Γᵣ)` for some
finite list of finite rooted gadgets (Definition 4.13). -/
def Implementable {W : Type*} (H : LoopedGraph W) (v : W → ZMod 2) : Prop :=
  ∃ Γs : List FinGadget, gadgetSumVec H Γs = v

theorem implementable_iff {W : Type*} (H : LoopedGraph W) (v : W → ZMod 2) :
    Implementable H v ↔ ∃ Γs : List FinGadget, gadgetSumVec H Γs = v := by
  rfl

/-- **Lemma 4.14 (addition)**: the sum of two implementable vectors is implementable. -/
theorem Implementable.add {W : Type*} {H : LoopedGraph W} {u v : W → ZMod 2}
    (hu : Implementable H u) (hv : Implementable H v) : Implementable H (u + v) := by
  obtain ⟨Γs, rfl⟩ := hu
  obtain ⟨Qs, rfl⟩ := hv
  refine ⟨Γs ++ Qs, ?_⟩
  simp [gadgetSumVec, List.map_append, List.sum_append]

/-- **Lemma 4.14 (multiplication)**: the coordinate-wise product of two implementable vectors is
implementable. -/
theorem Implementable.mul {W : Type*} {H : LoopedGraph W} {u v : W → ZMod 2}
    (hu : Implementable H u) (hv : Implementable H v) : Implementable H (u * v) := by
  obtain ⟨Γs, rfl⟩ := hu
  obtain ⟨Qs, rfl⟩ := hv
  have hmul_row (Γ : FinGadget) (Ls : List FinGadget) :
      ((Ls.map fun Q => finRootGlue Γ Q).map fun R => gadgetVec H R.toRooted).sum =
        gadgetVec H Γ.toRooted * (Ls.map fun Q => gadgetVec H Q.toRooted).sum := by
    induction Ls with
    | nil => simp
    | cons Q Ls ihQ =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      congr 1
      funext h
      simp only [Pi.mul_apply, gadgetVec]
      rw [rootedHomCount_congr (finRootGlueIso Γ Q) (RootedIso.refl ⟨H, h⟩),
        rootedHomCount_rootGlue, Nat.cast_mul]
  refine ⟨Γs.flatMap fun Γ => Qs.map fun Q => finRootGlue Γ Q, ?_⟩
  induction Γs with
  | nil => simp [gadgetSumVec]
  | cons Γ Γs ih =>
    simp only [gadgetSumVec, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, add_mul]
    rw [hmul_row Γ Qs]
    congr 1

/-- **Lemma 4.15 (all-ones vector)**: the all-ones vector is implementable using the 1-vertex
loopless graph. -/
theorem implementable_one {W : Type*} (H : LoopedGraph W) : Implementable H 1 := by
  refine ⟨[unitGadget], ?_⟩
  funext h
  simp only [gadgetSumVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    gadgetVec, Pi.one_apply]
  have h1 : rootedHomCount unitGadget.toRooted ⟨H, h⟩ = 1 := by
    rw [rootedHomCount_eq_card]
    have e : RootedHom unitGadget.toRooted ⟨H, h⟩ ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨fun _ => h, fun hadj => hadj.elim⟩, rfl⟩
        left_inv := fun f => by
          ext i
          have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; have h : i.1 < 0 + 1 := i.2; omega)
          subst hi
          exact f.map_root.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  rw [h1]
  rfl

/-- **Lemma 4.15 (orbit separation)**: for any finite involution-free `H` and vertices `x, y` in
distinct `Aut(H)`-orbits, an implementable vector takes different values at `x` and `y`. -/
theorem exists_implementable_separating {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) {x y : W}
    (horb : ¬ ∃ σ : Aut H, σ x = y) :
    ∃ v : W → ZMod 2, Implementable H v ∧ v x ≠ v y := by
  obtain ⟨Γ, hne⟩ := exists_distinguishing_gadget H hH horb
  refine ⟨gadgetVec H Γ.toRooted, ⟨[Γ], by simp [gadgetSumVec]⟩, fun heq => hne ?_⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp heq

/-- **Lemma 4.16**: if a set `S ⊆ (α → ZMod 2)` on a finite index type `α` contains the all-ones
vector and separates points, then the closure of `S` under `+` and `*` (equivalently
`Subring.closure S`) contains every standard basis vector `Pi.single i 1`. -/
theorem mem_subring_closure_single_of_separating {α : Type*} [Finite α] [DecidableEq α]
    (S : Set (α → ZMod 2)) (hone : (1 : α → ZMod 2) ∈ S)
    (hsep : ∀ i j : α, i ≠ j → ∃ v ∈ S, v i ≠ v j) (i : α) :
    Pi.single i (1 : ZMod 2) ∈ Subring.closure S := by
  have : Fintype α := Fintype.ofFinite α
  have hw : ∀ j : α, j ≠ i → ∃ w ∈ Subring.closure S, w i = 1 ∧ w j = 0 := by
    intro j hji
    obtain ⟨v, hvS, hvne⟩ := hsep i j hji.symm
    have hv : v ∈ Subring.closure S := Subring.subset_closure hvS
    have h1 : (1 : α → ZMod 2) ∈ Subring.closure S := Subring.subset_closure hone
    generalize hvi : v i = a
    generalize hvj : v j = b
    fin_cases a <;> fin_cases b
    · exact absurd (hvi.trans hvj.symm) hvne
    · refine ⟨v + 1, Subring.add_mem _ hv h1, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.one_apply, hvi]; rfl
      · simp only [Pi.add_apply, Pi.one_apply, hvj]; rfl
    · exact ⟨v, hv, hvi, hvj⟩
    · exact absurd (hvi.trans hvj.symm) hvne
  choose w hw_mem hwi hwj using hw
  have hprod_mem : (∏ j ∈ (Finset.univ.erase i).attach, w j.1 (Finset.ne_of_mem_erase j.2)) ∈
      Subring.closure S :=
    Subring.prod_mem _ fun j _ => hw_mem j.1 (Finset.ne_of_mem_erase j.2)
  convert hprod_mem using 1
  funext k
  rw [Finset.prod_apply]
  by_cases hki : k = i
  · subst hki
    rw [Pi.single_eq_same]
    symm
    refine Finset.prod_eq_one fun j _ => hwi j.1 (Finset.ne_of_mem_erase j.2)
  · rw [Pi.single_eq_of_ne hki]
    symm
    have hk_mem : (⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩ :
        {j // j ∈ Finset.univ.erase i}) ∈ (Finset.univ.erase i).attach := Finset.mem_attach _ _
    exact Finset.prod_eq_zero hk_mem (hwj k hki)

/-- Over `ZMod 2`, implementable vectors form a subring of `W → ZMod 2`. -/
def implementableSubring {W : Type*} (H : LoopedGraph W) : Subring (W → ZMod 2) where
  carrier := {v | Implementable H v}
  zero_mem' := ⟨[], by simp [gadgetSumVec]⟩
  one_mem' := implementable_one H
  add_mem' hu hv := hu.add hv
  mul_mem' hu hv := hu.mul hv
  neg_mem' {v} hv := by
    have : -v = v := by funext w; exact CharTwo.neg_eq (v w)
    rwa [this]

/-- **Lemma 4.17**: for any finite involution-free graph `H` and any `Aut(H)`-orbit `O`
(represented as `MulAction.orbit (Aut H) h₀`), its characteristic vector is implementable. -/
theorem implementable_orbitIndicator {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (h₀ : W) :
    Implementable H (fun h : W =>
      by classical exact if h ∈ MulAction.orbit (Aut H) h₀ then (1 : ZMod 2) else 0) := by
  classical
  let Orb := MulAction.orbitRel.Quotient (Aut H) W
  have : Finite Orb := Finite.of_surjective _ Quotient.mk_surjective
  let q : W → Orb := Quotient.mk (MulAction.orbitRel (Aut H) W)
  let liftVec (u : Orb → ZMod 2) : W → ZMod 2 := fun h => u (q h)
  let R : Subring (Orb → ZMod 2) :=
    { carrier := {u | Implementable H (liftVec u)}
      zero_mem' := ⟨[], by funext h; simp [gadgetSumVec, liftVec]⟩
      one_mem' := implementable_one H
      add_mem' := fun hu hv => hu.add hv
      mul_mem' := fun hu hv => hu.mul hv
      neg_mem' := fun {u} hu => by
        have hneg : liftVec (-u) = liftVec u := by
          funext h; exact CharTwo.neg_eq (u (q h))
        change Implementable H (liftVec (-u))
        rwa [hneg] }
  have h1 : (1 : Orb → ZMod 2) ∈ (R : Set (Orb → ZMod 2)) := R.one_mem
  have hsep : ∀ c₁ c₂ : Orb, c₁ ≠ c₂ → ∃ u ∈ (R : Set (Orb → ZMod 2)), u c₁ ≠ u c₂ := by
    intro c₁ c₂ hne
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    have horb : ¬ ∃ σ : Aut H, σ x = y := by
      rintro ⟨σ, hσ⟩
      apply hne
      apply Quotient.sound
      exact ⟨σ⁻¹, by simp [← hσ]⟩
    obtain ⟨Γ, hdist⟩ := exists_distinguishing_gadget H hH horb
    let u : Orb → ZMod 2 := Quotient.lift (gadgetVec H Γ.toRooted) fun a b hab => by
      obtain ⟨σ, rfl⟩ := hab
      exact gadgetVec_orbit_invariant H Γ.toRooted σ b
    refine ⟨u, ⟨[Γ], by funext h; simp [gadgetSumVec, liftVec, u, q]⟩, fun heq => hdist ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp heq
  have hsingle := mem_subring_closure_single_of_separating (R : Set (Orb → ZMod 2)) h1 hsep (q h₀)
  have hmem : Pi.single (q h₀) (1 : ZMod 2) ∈ R := by
    have hsub : Subring.closure (R : Set (Orb → ZMod 2)) ≤ R :=
      Subring.closure_le.mpr (le_refl _)
    exact hsub hsingle
  change Implementable H (liftVec (Pi.single (q h₀) (1 : ZMod 2))) at hmem
  convert hmem using 1
  funext h
  dsimp only [liftVec]
  by_cases hh : h ∈ MulAction.orbit (Aut H) h₀
  · have hq : q h = q h₀ := Quotient.sound hh
    rw [ite_eq_left_of_eq_true _ _ (eq_true hh), hq, Pi.single_eq_same]
  · have hq : q h ≠ q h₀ := fun heq => hh (Quotient.exact heq)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hh), Pi.single_eq_of_ne hq]

end Papers.toc_v011a002
