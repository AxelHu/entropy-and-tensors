import SteinerMatching.Barrier

/-! A tight-graph obstruction on an induced subset, in ambient coordinates. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι} {B U : Finset ι} {C : Finset (Finset ι)}

structure Block (D : Matrix ι) (p : Point ι) (B U : Finset ι) (C : Finset (Finset ι)) :
    Prop where
  many : U.card+2 ≤ C.card
  odd : ∀ S ∈ C, Odd S.card
  sub : ∀ S ∈ C, S ⊆ B
  avoid : ∀ S ∈ C, Disjoint S U
  apart : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → Disjoint S T
  linked : ∀ S ∈ C, ∀ x ∈ S, ∀ y ∈ B, y ∉ U → x≠y → D x y=edge x y p → y∈S

def tightGraph (D : Matrix ι) (p : Point ι) (sym : ∀ i j, D i j = D j i)
    (B : Finset ι) : SimpleGraph B where
  Adj i j := i.val≠j.val ∧ D i.val j.val = edge i.val j.val p
  symm := by
    intro i j h
    exact ⟨Ne.symm h.1,by rw [sym,edge_comm];exact h.2⟩
  loopless := ⟨fun i h => h.1 rfl⟩

lemma block_of {sym : ∀ i j, D i j = D j i} {u : Finset B} {c : Finset (Finset B)}
    (h : Barrier (tightGraph D p sym B) u c) : ∃ U C, Block D p B U C := by
  let e : B ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  let g : Finset B ↪ Finset ι := ⟨fun s => s.map e, fun _ _ h => (map_injective _ h)⟩
  have hdis (s t : Finset B) (hst : Disjoint s t) : Disjoint (g s) (g t) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,hij⟩ := mem_map.mp hy
    exact disjoint_left.mp hst hi ((e.injective hij) ▸ hj)
  refine ⟨u.map e,c.map g,?_,?_,?_,?_,?_,?_⟩
  · rw [card_map,card_map];exact h.many
  · intro S hS
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hS
    change Odd (s.map e).card
    rw [card_map];exact h.odd s hs
  · intro S hS x hx
    obtain ⟨s,_,rfl⟩ := mem_map.mp hS
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact i.property
  · intro S hS
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hS
    exact hdis _ _ (h.avoid _ hs)
  · intro S hS T hT hst
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hS
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hT
    exact hdis _ _ (h.apart _ hs _ ht (fun h => hst (congrArg g h)))
  intro S hS x hx y hy hny hne het
  obtain ⟨s,hs,rfl⟩ := mem_map.mp hS
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  let j : B := ⟨y,hy⟩
  have hj : j∉u := fun h => hny (mem_map.mpr ⟨j,h,rfl⟩)
  exact mem_map.mpr ⟨j,h.connected s hs _ hi j hj ⟨hne,het⟩,rfl⟩

lemma tight_matching (sym : ∀ i j, D i j = D j i) (he : Even B.card)
    (hn : ∀ U C, Block D p B U C → False) :
    ∃ σ : Partner B, ∀ i : B, D i (σ.mate i) = edge i.val (σ.mate i).val p := by
  have h : Even (Fintype.card B) := by simpa using he
  obtain ⟨σ,hσ⟩ := partners (tightGraph D p sym B) h (by
    intro u c hu
    obtain ⟨U,C,H⟩ := block_of hu
    exact hn U C H)
  exact ⟨σ,fun i => (hσ i).2⟩

end SteinerMatching.Dual
