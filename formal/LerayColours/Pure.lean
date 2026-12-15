import LerayColours.Rectangle

/-! Pure tensor moves and the two mixed terms in the square of the differential. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

lemma step_product (a : Arrow V k) (cf : Carry P f) (cg : Carry Q g) (s t : Finset V) :
    step a P Q (product f g) s t =
    mask P (a.δ f) s * g t + eps k s * f s * mask Q (a.δ g) t := by
  by_cases hs : s ∈ P
  swap
  · simp [step,hs,mask_no hs,cf.out hs]
  by_cases ht : t ∈ Q
  swap
  · simp [step,ht,mask_no ht,cg.out ht]
  rw [step_yes _ _ hs ht,mask_yes hs,mask_yes ht]
  unfold Arrow.δ
  rw [sum_mul,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro x _
    simp [column,product,mul_assoc]
  apply sum_congr rfl
  intro x _
  unfold product
  ring

lemma product_square (hp : Middle P) (hq : Middle Q) (cf : Carry P f) (cg : Carry Q g)
    (hs : s ∈ P) (ht : t ∈ Q) :
    a.δ (column (step a P Q (product f g)) t) s +
      eps k s * a.δ (step a P Q (product f g) s) t = 0 := by
  have h₁ : a.δ (column (step a P Q (product f g)) t) s =
      a.δ (mask P (a.δ f)) s * g t - eps k s * a.δ f s * mask Q (a.δ g) t := by
    simp only [Arrow.δ,column,step_product a cf cg,mul_sum,sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    rw [eps_drop k hx]
    ring
  have h₂ : a.δ (step a P Q (product f g) s) t =
      mask P (a.δ f) s * a.δ g t + eps k s * f s * a.δ (mask Q (a.δ g)) t := by
    simp only [Arrow.δ,step_product a cf cg,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [h₁,h₂,cf.comm hp hs,cg.comm hq ht,mask_yes hs,mask_yes ht]
  ring

lemma Rect.subtract (h : Rect a P Q n z) (hp : Middle P) (hq : Middle Q)
    (cf : Carry P f) (cg : Carry Q g) (df : Degree i f) (dg : Degree j g)
    (hn : i + j + 1 = n) : Rect a P Q n (z - step a P Q (product f g)) := by
  constructor
  · intro u v he
    by_contra hx
    exact he (by simp [h.inside.out hx,(step_in a P Q (product f g)).out hx])
  · intro u v he
    by_contra hx
    have hz : z u v = 0 := by_contra fun e => hx (h.size _ _ e)
    apply he
    simp only [Pi.sub_apply,hz,step_product a cf cg]
    have h₁ : mask P (a.δ f) u * g v = 0 := by
      by_contra e
      have := ((df.step a).cut P) _ (left_ne_zero_of_mul e)
      have := dg _ (right_ne_zero_of_mul e)
      omega
    have h₂ : eps k u * f u * mask Q (a.δ g) v = 0 := by
      by_contra e
      have := df _ (right_ne_zero_of_mul (left_ne_zero_of_mul e))
      have := ((dg.step a).cut Q) _ (right_ne_zero_of_mul e)
      omega
    rw [h₁,h₂,add_zero,sub_zero]
  intro u hu v hv
  rw [show column (z - step a P Q (product f g)) v =
    column z v - column (step a P Q (product f g)) v from rfl,a.sub,Pi.sub_apply,a.sub]
  rw [mul_sub,sub_add_sub_comm,h.cycle _ hu _ hv,product_square hp hq cf cg hu hv,sub_zero]

end LerayColours
