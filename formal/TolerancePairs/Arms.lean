import TolerancePairs.Pairs
import ToleranceTrees.Two

/-! Two central labels, each accompanied by its own pair of private labels. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {a b c d e f : V} {S : Finset V}

def arm (a b c d : V) :=
  univ.filter fun S : Finset V => a ∈ S ∧ b ∉ S ∧ (c ∉ S ∨ d ∉ S)

@[simp] lemma mem_arm : S ∈ arm a b c d ↔ a ∈ S ∧ b ∉ S ∧ (c ∉ S ∨ d ∉ S) := by
  simp [arm]

lemma arm_piece (a b c d : V) : Piece 2 (arm a b c d) := by
  let P := (arm a b c d).filter fun S => c ∈ S
  let Q := (arm a b c d).filter fun S => c ∉ S
  have hp : Piece 2 P := by
    apply Piece.interval (b:=(univ.erase b).erase d) (show #({a,c} : Finset V) ≤ 2 from card_le_two)
    intro S
    simp only [P,mem_filter,mem_arm,insert_subset_iff,singleton_subset_iff,subset_erase,
      subset_univ]
    tauto
  have hq : Piece 2 Q := by
    apply Piece.interval (b:=(univ.erase b).erase c) (show #({a} : Finset V) ≤ 2 by simp)
    intro S
    simp only [Q,mem_filter,mem_arm,singleton_subset_iff,subset_erase,subset_univ]
    tauto
  rw [show arm a b c d = P ∪ Q by ext; simp only [P,Q,mem_union,mem_filter]; tauto]
  exact hp.join hq (fun _ hs _ ht h => (mem_filter.mp ht).2 (h (mem_filter.mp hs).2))

def exampleK (a b c d e f : V) :=
  arm a b c d ∪ arm b a e f ∪ ((univ.erase a).erase b).powerset

@[simp] lemma mem_example : S ∈ exampleK a b c d e f ↔
    (a ∉ S ∨ b ∉ S) ∧ (a ∉ S ∨ c ∉ S ∨ d ∉ S) ∧ (b ∉ S ∨ e ∉ S ∨ f ∉ S) := by
  simp only [exampleK,mem_union,mem_arm,mem_powerset,subset_erase,subset_univ]
  tauto

lemma example_closed (a b c d e f : V) : Closed (exampleK a b c d e f) := by
  intro S T h he
  rw [mem_example] at he ⊢
  have go (i) (hi : i ∉ T) : i ∉ S := fun e => hi (h e)
  exact ⟨he.1.imp (go a) (go b),he.2.1.imp (go a) (Or.imp (go c) (go d)),
    he.2.2.imp (go b) (Or.imp (go e) (go f))⟩

lemma example_two (a b c d e f : V) : Collapses 2 (exampleK a b c d e f) := by
  have h := (arm_piece a b c d).join (arm_piece b a e f) (fun _ hs _ ht hh =>
    (mem_arm.mp ht).2.1 (hh (mem_arm.mp hs).1))
  apply h _ _ (simplex _)
  intro S hs T ht h'
  obtain ⟨⟨_,ha⟩,hb⟩ := subset_erase.mp (mem_powerset.mp ht) |>.imp_left subset_erase.mp
  rcases mem_union.mp hs with h|h
  · exact ha (h' (mem_arm.mp h).1)
  exact hb (h' (mem_arm.mp h).1)

end TolerancePairs
