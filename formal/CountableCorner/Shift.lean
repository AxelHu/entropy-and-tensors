import CountableCorner.FiniteRange

/-! The unilateral shift blocks approximation at an incomparable pair.
Only two adjacent coefficients of any relation are needed. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
namespace Shift
variable (x y : R)

def rows (i : ℕ) := y • gen R i - x • gen R (i+1)

lemma linked {z : Seq R} (h : z ∈ rel (rows x y)) (i : ℕ) :
    ∃ a b c : R, z i = y*a - x*b ∧ z (i+1) = y*c - x*a := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    have k : gen R (j+1) (i+1) = gen R j i := by simp [gen,Finsupp.single_apply]
    refine ⟨gen R j i,gen R (j+1) i,gen R j (i+1),?_⟩
    simp only [rows,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,k,and_self]
  | zero => exact ⟨0,0,0,by simp⟩
  | add v w _ _ h k =>
    obtain ⟨a,b,c,u,t⟩ := h
    obtain ⟨a',b',c',u',t'⟩ := k
    exact ⟨a+a',b+b',c+c',by rw [Finsupp.add_apply,u,u'];ring,
      by rw [Finsupp.add_apply,t,t'];ring⟩
  | smul r v _ h =>
    obtain ⟨a,b,c,u,t⟩ := h
    exact ⟨r*a,r*b,r*c,by rw [Finsupp.smul_apply,smul_eq_mul,u];ring,
      by rw [Finsupp.smul_apply,smul_eq_mul,t];ring⟩

lemma small {r s : R} (k : ¬ Div m x y) (g : y*r = x*s) : r ∈ m := by
  by_contra v
  exact k ⟨r,v,s,by rw [mul_comm r,g]⟩

lemma along (k : ¬ Div m x y) (l : ¬ Div m y x) {u v : Seq R}
    (h : y • u - x • v ∈ rel (rows x y)) (i : ℕ) : v (i+1) - u i ∈ m := by
  obtain ⟨a,b,c,t,w⟩ := linked x y h i
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at t w
  have z : u i - a ∈ m := small x y (s := v i - b) k (by
    rw [mul_sub,mul_sub];linear_combination t)
  have p : v (i+1) - a ∈ m := small y x (s := u (i+1) - c) l (by
    rw [mul_sub,mul_sub];linear_combination -w)
  simpa using m.sub_mem p z

end Shift
end
end CountableCorner
