import DyadicLift.Power

/-! Errors are symmetrizations *of* the layer, not symmetric elements in it. -/
namespace DyadicLift
variable {R : Type*} [Ring R] [StarRing R]

def tr (x : R) := x + star x
lemma tr_star (x : R) : star (tr x)=tr x := by simp [tr,add_comm]
lemma tr_add (x y : R) : tr (x+y)=tr x+tr y := by
  simp only [tr,star_add]
  abel
lemma tr_sand (x y : R) : tr (star y*x*y) = star y*tr x*y := by
  simp only [tr,star_mul,star_star,mul_add,add_mul,mul_assoc]

namespace Seed
variable {K : Seed R} {n m : ℕ} {x y : R}

def SymAt (K : Seed R) (n : ℕ) (x : R) := ∃ u, K.At n u ∧ tr u=x

lemma At.symm (h : K.At n x) : K.SymAt n (tr x) := ⟨_,h,rfl⟩
lemma SymAt.starred (h : K.SymAt n x) : star x=x := by
  obtain ⟨_,_,rfl⟩ := h
  exact tr_star _
lemma SymAt.atDepth (h : K.SymAt n x) : K.At n x := by
  obtain ⟨_,a,rfl⟩ := h
  exact a.plus a.starred
lemma SymAt.add (h : K.SymAt n x) (g : K.SymAt n y) : K.SymAt n (x+y) := by
  obtain ⟨u,a,rfl⟩ := h
  obtain ⟨v,b,rfl⟩ := g
  rw [← tr_add]
  exact (a.plus b).symm
lemma SymAt.neg (h : K.SymAt n x) : K.SymAt n (-x) := by
  obtain ⟨u,a,rfl⟩ := h
  exact ⟨_,a.neg,by simp [tr,add_comm]⟩
lemma SymAt.sub (h : K.SymAt n x) (g : K.SymAt n y) : K.SymAt n (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg
lemma SymAt.shrink (h : K.SymAt n x) (mn : m ≤ n) : K.SymAt m x := by
  obtain ⟨_,a,rfl⟩ := h
  exact (a.shrink mn).symm
lemma SymAt.sand (h : K.SymAt n x) (g : K.At m y) :
    K.SymAt (m+n+m) (star y*x*y) := by
  obtain ⟨_,a,rfl⟩ := h
  rw [← tr_sand]
  exact ((g.starred.mul a).mul g).symm
lemma SymAt.sand0 (h : K.SymAt n x) (r : R) : K.SymAt n (star r*x*r) :=
  (h.sand (.base r)).shrink (by omega)
lemma symZero (K : Seed R) (n : ℕ) : K.SymAt n 0 :=
  ⟨0,K.zeroAt n,by simp [tr]⟩

def Refined (K : Seed R) := ∀ x ∈ K.sub, K.SymAt 0 (star x*x)

lemma norm (refined : K.Refined) (h : K.At n x) (pos : 1 ≤ n) :
    K.SymAt (2*n-2) (star x*x) := by
  induction h with
  | base => omega
  | @step i u v a b _ =>
    rw [star_mul,show star v * star u * (u*v) = star v*(star u*u)*v by simp [mul_assoc]]
    exact ((refined _ a).sand b).shrink (by omega)
  | @plus i u v a b c d =>
    have e := ((a.starred.mul b).symm).shrink (m:=2*i-2) (by omega)
    rw [star_add,show (star u+star v)*(u+v) =
        star u*u+star v*v+tr (star u*v) by
          rw [tr,star_mul,star_star]
          noncomm_ring]
    exact ((c pos).add (d pos)).add e

end Seed
end DyadicLift
