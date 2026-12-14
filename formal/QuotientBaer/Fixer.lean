import QuotientBaer.Basics

/-! Patch a countable list of compatible partial multipliers. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


def Agrees (a b x y : R) := (a ∣ b ∧ b*x=b*y) ∨ (b ∣ a ∧ a*y=a*x)

def Fixer (R : Type u) [CommRing R] : Prop :=
  ∀ a x : ℕ → R, (∀ i j, Agrees (a i) (a j) (x i) (x j)) →
    ∃ t : R, ∀ i, a i*t=a i*x i

lemma combine {w z x y : R} (hx : a ∣ w) (hy : b ∣ z) (h : a ∣ b ∧ b*x=b*y) :
    a ∣ w+z ∧ w*x + z*y = (w+z)*x := by
  refine ⟨dvd_add hx (h.1.trans hy),?_⟩
  obtain ⟨u,rfl⟩ := hy
  rw [add_mul,mul_right_comm b _ y,←h.2,mul_right_comm]

lemma fix_of_baer (b : Baer R) : Fixer R := by
  intro a x c
  let V := CountableCorner.graph a x
  have q (z : R × R) (hz : z ∈ V) : ∃ i, a i ∣ z.1 ∧ z.2=z.1*x i := by
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨i,dvd_refl _,rfl⟩
    | zero => exact ⟨0,dvd_zero _,(zero_mul _).symm⟩
    | add z w _ _ l r =>
      obtain ⟨i,d,e⟩ := l
      obtain ⟨j,g,f⟩ := r
      rw [Prod.fst_add,Prod.snd_add,e,f]
      rcases c i j with a|a
      · exact ⟨i,combine d g a⟩
      rw [add_comm z.1,add_comm (z.1 * x i)]
      exact ⟨j,combine g d a⟩
    | smul r z _ l =>
      obtain ⟨i,d,e⟩ := l
      exact ⟨i,dvd_mul_of_dvd_right d _,by rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        smul_eq_mul,e,mul_assoc]⟩
  have h : GraphLike V := by
    intro z hz t
    obtain ⟨i,_,p⟩ := q z hz
    rw [p,t,zero_mul]
  obtain ⟨u,w⟩ := b V ⟨_,rfl⟩ h
  exact ⟨u,fun i => w (a i,a i*x i) (subset_span (Set.mem_range_self i))⟩
end
end QuotientBaer
