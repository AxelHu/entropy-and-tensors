import SteinerMatching.Steps
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! The alternative in Tutte's theorem as finite disjoint odd vertex sets. -/
noncomputable section
open Finset SimpleGraph
namespace SteinerMatching
variable {V : Type*}
set_option maxHeartbeats 1400000

structure Partner (V : Type*) where
  mate : V → V
  invol : Function.Involutive mate
  ne : ∀ i, i ≠ mate i

structure Barrier (G : SimpleGraph V) (U : Finset V) (C : Finset (Finset V)) : Prop where
  many : U.card+2 ≤ C.card
  odd : ∀ S ∈ C, Odd S.card
  avoid : ∀ S ∈ C, Disjoint S U
  apart : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → Disjoint S T
  connected : ∀ S ∈ C, ∀ x ∈ S, ∀ y ∉ U, G.Adj x y → y∈S

lemma obstruction [Fintype V] (G : SimpleGraph V) (he : Even (Fintype.card V))
    {u : Set V} (hu : G.IsTutteViolator u) :
    ∃ U C, Barrier G U C := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts u
  let e : H.verts ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let f := fun c : H.coe.ConnectedComponent => c.supp.toFinset.map e
  let A := H.coe.oddComponents.toFinset
  have ho (c) (hc : c ∈ A) : Odd (f c).card := by
    simp only [f,card_map,← Set.ncard_eq_toFinset_card']
    have hc' : c ∈ H.coe.oddComponents := Set.mem_toFinset.mp hc
    exact hc'
  have heq (c d) {x} (hc : x∈f c) (hd : x∈f d) : c=d := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hc
    obtain ⟨j,hj,hij⟩ := mem_map.mp hd
    have hji := e.injective hij
    subst j
    exact ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  have hi : (A.image f).card = A.card := by
    apply card_image_iff.mpr
    intro c hc d _ hcd
    obtain ⟨x,hx⟩ := card_pos.mp (ho c hc).pos
    exact heq c d hx (hcd ▸ hx)
  refine ⟨u.toFinset,A.image f,?_,?_,?_,?_,?_⟩
  · rw [hi,← Set.ncard_eq_toFinset_card']
    change u.ncard < H.coe.oddComponents.ncard at hu
    change u.ncard+2 ≤ H.coe.oddComponents.toFinset.card
    rw [← Set.ncard_eq_toFinset_card']
    have hp := odd_ncard_oddComponents H.coe
    have hv : H.verts = uᶜ := by ext x;simp [H,Subgraph.deleteVerts]
    have hn : Nat.card H.verts = Fintype.card V-u.ncard := by
      rw [Nat.card_coe_set_eq,hv,Set.ncard_compl,Nat.card_eq_fintype_card]
    rw [hn,Nat.odd_iff,Nat.odd_iff] at hp
    have ub : u.ncard ≤ Fintype.card V := by
      rw [Set.ncard_eq_toFinset_card'];exact card_le_univ _
    rw [Nat.even_iff] at he
    omega
  · intro S hS
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hS
    exact ho c hc
  · intro S hS
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    apply Finset.disjoint_left.mpr
    intro x hx hxu
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.property.2 (Set.mem_toFinset.mp hxu)
  · intro S hS T hT hst
    obtain ⟨c,_,rfl⟩ := mem_image.mp hS
    obtain ⟨d,_,rfl⟩ := mem_image.mp hT
    exact Finset.disjoint_left.mpr fun _ hc hd => hst (congrArg f (heq c d hc hd))
  intro S hS x hx y hy hadj
  obtain ⟨c,_,rfl⟩ := mem_image.mp hS
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  have hy' : y ∉ u := fun h => hy (Set.mem_toFinset.mpr h)
  let j : H.verts := ⟨y,by simp [H,Subgraph.deleteVerts,hy']⟩
  have ha : H.coe.Adj i j := by
    rw [Subgraph.coe_adj]
    exact Subgraph.deleteVerts_adj.mpr ⟨i.property.1,i.property.2,j.property.1,j.property.2,
      Subgraph.top_adj.mpr hadj⟩
  exact mem_map.mpr ⟨j,Set.mem_toFinset.mpr ((c.mem_supp_congr_adj ha).mp
    (Set.mem_toFinset.mp hi)),rfl⟩

lemma partners [Fintype V] (G : SimpleGraph V) (he : Even (Fintype.card V))
    (h : ∀ U C, Barrier G U C → False) :
    ∃ σ : Partner V, ∀ i, G.Adj i (σ.mate i) := by
  have hh : ∀ u, ¬ G.IsTutteViolator u := by
    intro u hu
    obtain ⟨U,C,hc⟩ := obstruction G he hu
    exact h U C hc
  obtain ⟨M,hM⟩ := tutte.mpr hh
  have hm := Subgraph.isPerfectMatching_iff.mp hM
  choose g hg using fun i => (hm i).exists
  have ha (i) := M.adj_sub (hg i)
  exact ⟨⟨g,(fun i => (hm _).unique (hg _) (hg i).symm),fun i => (ha i).ne⟩,ha⟩

end SteinerMatching
