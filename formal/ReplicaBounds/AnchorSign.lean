import ReplicaBounds.Pauli
import ReplicaBounds.Filter

/-!
A local phase factorization of the Bell chart. An anchor and a dual
witness intersect in a single vertical axis, forcing the local
vertical phase differences to have order dividing two. The selector
of their slope splits the binary support code.
-/
namespace ReplicaBounds
open Finset Pauli
variable {I T : Type*} [Fintype I] [AddCommGroup T]

def vert : Axis := (0,1)

def localSum (f : I → Axis → T) (x : I → Axis) : T := ∑ i, f i (x i)

theorem isolated (f : I → Axis → T) (x u v : I → Axis) (i : I)
    (ui : u i = vert) (vi : v i = vert)
    (solo : ∀ j, j ≠ i → u j = 0 ∨ v j = 0)
    (pol : localSum f (x+u+v) + localSum f x =
           localSum f (x+u) + localSum f (x+v)) :
    (f i (x i+vert) - f i (x i)) + (f i (x i+vert) - f i (x i)) = 0 := by
  classical
  have e := sub_eq_zero.mpr pol
  unfold localSum at e
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, sum_eq_single i] at e
  · simp only [Pi.add_apply,ui,vi,add_assoc,show vert+vert=0 by decide,add_zero] at e
    rw [sub_eq_zero] at e
    rw [sub_add_sub_comm,← e,sub_self]
  · intro j _ hj
    rcases solo j hj with p | p
    · simp [p,add_comm]
    · simp [p]
  · simp

variable (e : Bit →+ T)

theorem slope (f : Axis → T) (two : ∀ t : T, t+t = 0 → ∃ x, t=e x)
    (h : ∀ x, (f (x,1)-f (x,0)) + (f (x,1)-f (x,0)) = 0) :
    ∃ a b : Bit, ∀ x z, f (x,z) = f (x,0) + e ((a+b*x)*z) := by
  obtain ⟨a,p⟩ := two _ (h 0)
  obtain ⟨c,q⟩ := two _ (h 1)
  refine ⟨a,c-a,fun x z => ?_⟩
  have cases : ∀ r : Bit, r = 0 ∨ r = 1 := by decide
  rcases cases z with r|r
  · simp [r]
  · rw [r,mul_one]
    rcases cases x with s|s
    · rw [s,mul_zero,add_zero,← p]; abel
    · rw [s,mul_one,add_sub_cancel,← q]; abel

def bitDot (a b : I → Bit) : Bit := ∑ i, a i * b i

theorem split_support (H : AddSubgroup (I → Bit)) (a b : I → Bit)
    (closure : ∀ x ∈ H, ∀ z, (∀ y ∈ H, bitDot y z=0) →
      bitDot (a+select b x) z=0)
    (dual : ∀ y, (∀ z, (∀ x ∈ H, bitDot x z=0) → bitDot y z=0) → y∈H) :
    a ∈ H ∧ ∀ x ∈ H, select b x ∈ H ∧ x-select b x ∈ H := by
  have v := fun x hx => dual _ (closure x hx)
  have ha : a ∈ H := by
    have s : select b 0 = 0 := funext fun i => mul_zero _
    simpa only [s,add_zero] using v 0 H.zero_mem
  refine ⟨ha,fun x hx => ?_⟩
  have hb : select b x ∈ H := by simpa using H.sub_mem (v x hx) ha
  exact ⟨hb,H.sub_mem hx hb⟩

theorem cross_phase (z x a b : I → Bit) :
    bitDot (a+select b x) z = bitDot a z + bitDot (select b x) z := by
  simp [bitDot,add_mul,sum_add_distrib]

end ReplicaBounds
