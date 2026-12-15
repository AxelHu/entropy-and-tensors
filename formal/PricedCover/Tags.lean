import PricedCover.Digits

/-! One scalar tensor, with one independent tag per edge. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V]
  (c : (I → V) → ℕ)
  (K : I → Obs p m V) (L : Obs p m (I → V))

abbrev Data (p m : ℕ) (I V : Type) := I → V → Cyc p m
abbrev Tags (p m : ℕ) (I V : Type) := (I → V) → Cyc p m
abbrev Form (p m : ℕ) (I V : Type) := Data p m I V → Tags p m I V → Cyc p m

def edge (d : I → V) (x : Data p m I V) (z : Tags p m I V) : Cyc p m :=
  (∏ i, x i (d i)) * (p^(m-c d) • z d)

def tensor : Form p m I V := fun x z => ∑ d, edge c d x z

lemma tensor_sub (x : Data p m I V) (z w : Tags p m I V) :
    tensor c x (z-w) = tensor c x z - tensor c x w := by
  simp only [tensor,edge,Pi.sub_apply,smul_sub,mul_sub,sum_sub_distrib]

def Serves (g : (I → ℕ) → ℕ) : Prop :=
  ∀ (x : Data p m I V) (t : I → ℕ), (∀ i, p^(t i) • x i ∈ K i) →
    ∀ z ∈ L, p^(g t) • tensor c x z = 0

variable [NeZero p] (D : Finset (I → V))
omit [Fintype I] [DecidableEq I] [Fintype V] in
open scoped Classical in
def pad (m : ℕ) (z : Digits p (fun d : D => c d)) : Tags p m I V :=
  fun d => if h : d ∈ D then (((z ⟨d,h⟩).val:ℤ):Cyc p m) else 0

lemma evaluate (u : I → V → V → ℤ) (z : Digits p (fun d : D => c d)) (e : D) :
    tensor c (fun i => reduce p m (u i (e.val i))) (pad c D m z) =
      act (fun a b : D => mat u a b) (liftDigits m z) e := by
  classical
  unfold tensor
  rw [←sum_subset (subset_univ D) (by
    intro d _ hd
    simp [edge,pad,hd])]
  rw [sum_subtype D (p:=fun d => d ∈ D) (fun _ => Iff.rfl)]
  unfold act
  apply sum_congr rfl
  intro d _
  simp [mat,edge,reduce_eq,Int.cast_prod,pad,d.property,liftDigits,up]

lemma tag_bound (hp : p.Prime) (hc : ∀ d, c d ≤ m)
    (g : (I → ℕ) → ℕ) (h : Serves c K L g)
    (t : (I → V) → ℕ)
    (te : ∀ e : D, t e = g fun i => price (K i) hp (e.val i))
    (ht : ∀ e : D, t e ≤ c e) :
    p^(∑ e : D, (c e - t e)) ≤ size L := by
  classical
  choose u hu hu₁ hu₂ using fun i v => hasRow (K i) hp v
  let M := fun a b : D => mat u a b
  let C := fun d : D => c d
  let q (z : Digits p C) := L.mkQ (pad c D m z)
  let f (z : Digits p C) := act M (liftDigits m z)
  have hi : Injective f := (principal (m:=m) hp u hu₁ hu₂ D).comp
    (lift_injective hp (fun d : D => hc d))
  letI : Finite ((Tags p m I V) ⧸ L) := Finite.of_surjective _ L.mkQ_surjective
  apply count_tags hp C (fun d : D => t d) (fun d => hc d) ht q f hi
  intro z w eq e
  have mem : pad c D m z - pad c D m w ∈ L := (Submodule.Quotient.eq L).mp eq
  have j := h (fun i => reduce p m (u i (e.val i))) (fun i => price (K i) hp (e.val i))
    (fun i => hu i (e.val i)) _ mem
  rw [←te e,tensor_sub,evaluate c D u z e,evaluate c D u w e] at j
  exact j

end
end PricedCover
