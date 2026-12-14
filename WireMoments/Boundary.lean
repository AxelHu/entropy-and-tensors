import WireMoments.Current
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The short terminal paths read one current from each arm. -/
namespace WireMoments
open Finset
variable {I K : Type*} [Fintype I]

def fee [CommRing K] (T : Equiv.Perm I) (x y : I → K) :=
  ∑ i, (x i-x (T i))*y i

namespace Stencil
variable {n : ℕ} (p : Stencil I n)

section
variable [AddCommGroup K]

omit [Fintype I] in
theorem path {R P : Equiv.Perm I} {x v : I → K} (h : arm R P x v = 0)
    {i j k : I} (a : P i=j) (b : P j=k) (c : R k=i) :
    x k - x i = cur R v j := by
  have hi := congrFun h i
  have hj := congrFun h j
  rw [arm,a,Pi.zero_apply] at hi
  rw [arm,b,c,Pi.zero_apply] at hj
  unfold cur
  rw [← sub_eq_zero]
  calc
    _ = -((x i - x j + v i - v (R j))+(x j - x k + v j - v i)) := by abel
    _ = 0 := by rw [hi,hj,zero_add,neg_zero]

omit [Fintype I] in
theorem short {R P : Equiv.Perm I} {x v : I → K} (h : arm R P x v = 0)
    {i j : I} (a : P i=j) (b : R j=i) : x i = x j := by
  have hi := congrFun h i
  rwa [arm,a,b,Pi.zero_apply,add_sub_cancel_right,sub_eq_zero] at hi

end
variable [CommRing K] {x y v : I → K}

theorem terminal (hx : arm p.R p.W x v = 0) (hy : arm p.twist p.S y v = 0) :
    fee p.T x y = cur p.R v (p.A n) * cur p.R v p.s := by
  classical
  have e0 := short hx p.west.1 p.coreR.2.2
  have e1 := path hx p.west.2.1 p.west.2.2 p.coreR.2.1
  have f0 := short hy p.south.1 (by
    rw [twist,Equiv.trans_apply,p.coreT.1,p.coreR.2.1])
  have f1 := path hy p.south.2.1 p.south.2.2 (by
    rw [twist,Equiv.trans_apply,p.coreT.2.1,p.coreR.2.2])
  have fixed : p.T p.s=p.s := by
    rcases p.entry with ⟨_,h⟩|⟨⟨k,hk⟩,h⟩
    · rw [h,p.ta 0 (by omega)]
    · rw [h,p.tc 0 (by omega)]
  rw [show cur p.twist v p.s = cur p.R v p.s by
    rw [cur,twist,Equiv.trans_apply,fixed,cur]] at f1
  unfold fee
  rw [← sum_subset (subset_univ {p.a,p.b,p.c}) (by
    intro i _ h
    simp only [mem_insert,mem_singleton,not_or] at h
    rw [p.fixed i h.1 h.2.1 h.2.2,sub_self,zero_mul])]
  obtain ⟨ab,bc,ac⟩ := p.distinct
  simp only [sum_insert (by simp [ab,ac] : p.a ∉ ({p.b,p.c} : Finset I)),
    sum_insert (by simp [bc] : p.b ∉ ({p.c} : Finset I)),sum_singleton,p.coreT.1,
    p.coreT.2.1,p.coreT.2.2]
  rw [← e1,← f1,e0,f0]
  ring

theorem output (hx : arm p.R p.W x v = 0) (hy : arm p.twist p.S y v = 0) :
    fee p.T x y = 2^n * cur p.R v (p.A 0) * cur p.R v (p.A 0) := by
  rw [p.terminal hx hy,p.lift_current hx hy n (le_refl n),p.input,
    mul_mul_mul_comm,← mul_pow,neg_mul_neg,mul_one,mul_assoc]

end Stencil
end WireMoments
