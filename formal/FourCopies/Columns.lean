import FourCopies.Pair

/-! One column of an arbitrary power isometry detects a trace-module inclusion. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]
variable {I : Type*} [DecidableEq I]

theorem norm_sum {a : R} (h : Symm a) (u : I → R) (s : Finset I) :
    Match (∑ i ∈ s, star (u i)*a*u i) (star (∑ i ∈ s,u i)*a*(∑ i ∈ s,u i)) := by
  induction s using Finset.induction_on with
  | empty => simp [Match.refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((Match.refl _).add ih).trans (norm_add h _ _)

variable [Fintype I]

theorem column {a b : R} {m : Matrix I I R} (symm : Symm a)
    (s : star m * Matrix.scalar I a * m = Matrix.scalar I b) (i : I) :
    Reach b a := by
  have e := congrArg (fun k : Matrix I I R => k i i) s
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Matrix.scalar_apply,Matrix.diagonal_apply,ite_true,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ] at e
  exact ⟨∑ j,m j i,by rw [← e]; exact norm_sum symm (fun j => m j i) _⟩

theorem mutual_reach [Finite R] {a b : R} (ha : Symm a) (hb : Symm b) (ub : IsUnit b)
    (p : Similar (Matrix.scalar I a) (Matrix.scalar I b)) (i : I) :
    Reach b a ∧ Reach a b := by
  have r := p.reverse (ub.map (Matrix.scalar I))
  obtain ⟨_,e⟩ := p
  obtain ⟨_,f⟩ := r
  exact ⟨column ha e i,column hb f i⟩

end FourCopies
