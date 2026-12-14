import CyclicCovers.Weights

/-! Integer coefficient recurrences for the two infinitesimal unipotent
actions. Append an edge by multiplying by xᵢyⱼ − yᵢxⱼ. -/
namespace CyclicCovers
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Coef (I : Type*) := Vec I → ℤ

def up (l : Vec I) (f : Coef I) (a : Vec I) :=
  ∑ k, (l k - a k + 1) * f (a - dir k)

def down (f : Coef I) (a : Vec I) :=
  ∑ k, (a k + 1) * f (a + dir k)

structure Singlet (l : Vec I) (m : ℕ) (f : Coef I) : Prop where
  nonzero : ∃ a, f a ≠ 0
  support : ∀ {a}, f a ≠ 0 → a ∈ box l
  degree : ∀ {a}, f a ≠ 0 → ∑ i, a i = m
  up_eq : ∀ a, up l f a = 0
  down_eq : ∀ a, down f a = 0

lemma start : ∃ f, Singlet (0 : Vec I) 0 f := by
  let f : Coef I := fun a => if a = 0 then 1 else 0
  have e {a : Vec I} (h : f a ≠ 0) : a = 0 := by
    by_contra ha
    exact h (if_neg ha)
  refine ⟨f,⟨0,by simp [f]⟩,?_,?_,?_,?_⟩
  · intro a h; rw [e h]; exact box_iff.mpr (fun _ => ⟨le_rfl,le_rfl⟩)
  · intro a h; rw [e h]; simp
  · intro a
    apply sum_eq_zero
    intro k _
    by_cases h : f (a - dir k) = 0
    · simp [h]
    rw [sub_eq_zero.mp (e h),dir_eq,Pi.zero_apply]
    ring
  · intro a
    apply sum_eq_zero
    intro k _
    by_cases h : f (a + dir k) = 0
    · simp [h]
    have hc := congrFun (e h) k
    rw [Pi.add_apply,dir_eq,Pi.zero_apply] at hc
    rw [hc,zero_mul]

def xm (i : I) (f : Coef I) (a : Vec I) := f (a - dir i)

lemma single_term (f : Coef I) (i : I) (a : Vec I) :
    ∑ k, dir i k * f (a - dir k) = f (a - dir i) := by
  rw [sum_eq_single i]
  · rw [dir_eq,one_mul]
  · intro k _ h; rw [dir_ne h.symm,zero_mul]
  simp

lemma up_xm (i j : I) (l : Vec I) (f : Coef I) (a : Vec I) :
    up (l + dir i + dir j) (xm i f) a =
    up l f (a - dir i) + f (a - dir i - dir j) := by
  unfold up
  rw [← single_term f j (a - dir i),← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [xm,sub_right_comm a,Pi.add_apply,Pi.add_apply,Pi.sub_apply]
  ring

lemma down_xm (i : I) (f : Coef I) (a : Vec I) :
    down (xm i f) a = down f (a - dir i) + f a := by
  have e : ∑ k, dir i k * f (a - dir i + dir k) = f a := by
    rw [sum_eq_single i]
    · rw [sub_add_cancel,dir_eq,one_mul]
    · intro k _ h; rw [dir_ne h.symm,zero_mul]
    simp
  unfold down
  rw [← e,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [xm,add_sub_right_comm,Pi.sub_apply]
  ring

lemma up_sub (l : Vec I) (f g : Coef I) (a : Vec I) :
    up l (f-g) a = up l f a - up l g a := by
  simp only [up,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma down_sub (f g : Coef I) (a : Vec I) :
    down (f-g) a = down f a - down g a := by
  simp only [down,Pi.sub_apply,mul_sub,sum_sub_distrib]

end CyclicCovers
