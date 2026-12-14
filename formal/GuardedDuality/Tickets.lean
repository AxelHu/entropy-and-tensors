import GuardedDuality.Finished
import Mathlib.GroupTheory.Index

/-! # The 117 tickets, and their coset coordinates -/
namespace GuardedDuality.Channel

inductive Ticket where
  | tag (i : Point)
  | next (i : Point) (S : {S : Finset Point // i ∉ S})
  | total (S : Finset Point)
  deriving Fintype

namespace Ticket
open scoped Classical
noncomputable section
instance : Nonempty Ticket := ⟨total ∅⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma count : Fintype.card Ticket = 117 := by decide +kernel

def ctx : Ticket → Finset Point
  | tag _ => ∅
  | next _ S => S.val
  | total S => S

def aim : Ticket → Finset Point
  | tag i => {i}
  | next i S => S.val ∪ {i}
  | total _ => Finset.univ

def can : Ticket → Set (Option Point)
  | tag i => {some i,none}
  | next i _ => {some i}
  | total _ => {none}

lemma subset (t : Ticket) : t.ctx ⊆ t.aim := by
  cases t <;> simp [ctx,aim]

lemma apart (t : Ticket) (m) (h : m ∈ t.ctx.image some) : m ∉ t.can := by
  cases t with
  | tag _ => simp [ctx] at h
  | next i S =>
    obtain ⟨j,w,rfl⟩ := Finset.mem_image.mp h
    simp [can]
    exact fun e => S.property (e ▸ w)
  | total _ =>
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    simp [can]

lemma outside (m : Option Point) : ∃ t : Ticket, m ∉ t.ctx.image some ∧ m ∉ t.can := by
  cases m with
  | some i => exact ⟨total ∅,by simp [ctx,can]⟩
  | none => exact ⟨next .a ⟨∅,by simp⟩,by simp [ctx,can]⟩

end
end Ticket

open scoped Classical
noncomputable section

structure Source (G : Type) [Group G] where
  face : Finset Point → Subgroup G
  criterion : ∀ S x, x ∈ face S ↔ ∀ i ∈ S, x ∈ face {i}

namespace Source
variable {G : Type} [Group G] (b : Source G)

lemma anti {S T} (h : S ⊆ T) : b.face T ≤ b.face S :=
  fun x hx => (b.criterion S x).mpr fun i hi => (b.criterion T x).mp hx i (h hi)

lemma empty : b.face ∅ = ⊤ := by
  ext x
  simp [b.criterion ∅ x]

def width (t : Ticket) := (b.face t.aim).relIndex (b.face t.ctx)

lemma area (t : Ticket) :
    b.width t * (b.face t.ctx).index = (b.face t.aim).index :=
  Subgroup.relIndex_mul_index (b.anti t.subset)

variable [Finite G]

lemma positive (S) : 0 < (b.face S).index := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_pos

lemma wide (t : Ticket) : 0 < b.width t := by
  have u := b.positive t.aim
  rw [← b.area t] at u
  exact Nat.pos_of_mul_pos_right u

instance (t : Ticket) : NeZero (b.width t) := ⟨(b.wide t).ne'⟩

def chart (t : Ticket) :
    (G ⧸ b.face t.aim) ≃ (G ⧸ b.face t.ctx) × Fin (b.width t) :=
  (Subgroup.quotientEquivProdOfLE (b.anti t.subset)).trans
    ((Equiv.refl _).prodCongr (Finite.equivFin _))

def label (t : Ticket) (x : G) := (b.chart t x).2

def split (t : Ticket) :
    G ≃ ((G ⧸ b.face t.ctx) × Fin (b.width t)) × b.face t.aim :=
  Subgroup.groupEquivQuotientProdSubgroup.trans ((b.chart t).prodCongr (Equiv.refl _))

lemma split_fst (t : Ticket) (x : G) : (b.split t x).1.1 = (x : G ⧸ b.face t.ctx) := rfl
lemma split_snd (t : Ticket) (x : G) : (b.split t x).1.2 = b.label t x := rfl

lemma same {t : Ticket} {x y : G} (e : x⁻¹ * y ∈ b.face t.aim) :
    b.label t x = b.label t y :=
  congrArg (fun z => (b.chart t z).2) (QuotientGroup.eq.mpr e)

end Source
end
end GuardedDuality.Channel
