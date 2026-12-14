import FourCopies.Columns
import FourCopies.Normalize
import FourCopies.Dyadic
import FourCopies.Odd

/-!
The one-positive and one-negative criterion, and a conditional
four-copy theorem. Only the residue-field input is a hypothesis
in the dyadic part.
-/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

def ac (e : R) := join e (-e)

theorem ac_reach {e a : R} (se : Symm e) (h : Similar (ac e) (ac a)) :
    Reach a e := by
  obtain ⟨u,h⟩ := h
  have d := congrArg (fun m : Two R => m 0 0) h
  simp [ac,join,Matrix.star_eq_conjTranspose,Matrix.mul_apply,
    Fin.sum_univ_two] at d
  let x := u 0 0
  let y := u 1 0
  have m : Match a (star x*e*x+star y*e*y) := by
    refine ⟨-(star y * e * y),?_⟩
    unfold Symm at se
    rw [← d]
    unfold x y
    simp only [tr,star_mul,star_neg,star_star,se]
    noncomm_ring
  exact ⟨x+y,m.trans (norm_add se _ _)⟩

theorem normalized [Finite R] {e : R} (se : Symm e) (ue : IsUnit e)
    (m : Reach e 1 ∧ Reach 1 e) :
    ∃ a, Symm a ∧ IsUnit a ∧ Match a 1 ∧ Similar a e := by
  obtain ⟨x,hx,hm⟩ := normalize (show Symm (1:R) from star_one _) se m.2 m.1
  have sa : Symm (star x*e*x) := by unfold Symm at *; simp [se,mul_assoc]
  have ua := (hx.star.mul ue).mul hx
  exact ⟨_,sa,ua,hm.symm,(Similar.reverse ⟨x,rfl⟩ ua)⟩

theorem pair_test [Finite R] {e : R} (se : Symm e) (ue : IsUnit e) :
    Similar (ac 1) (ac e) ↔ Reach e 1 ∧ Reach 1 e := by
  constructor
  · intro t
    exact ⟨ac_reach (star_one _) t,ac_reach se (t.reverse (joined_units ue ue.neg))⟩
  · intro h
    obtain ⟨a,sa,ua,ma,x,hx⟩ := normalized se ue h
    have pos : Similar a e := ⟨x,hx⟩
    have neg : Similar (-a) (-e) := ⟨x,by simp [hx]⟩
    exact (mixed sa ua ma).trans (pos.both neg)

theorem from_power [Finite R] {e : R} (se : Symm e) (ue : IsUnit e)
    {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    (w : Similar 1 (Matrix.scalar I e)) : Similar (ac 1) (ac e) := by
  have q : Similar (Matrix.scalar I (1:R)) (Matrix.scalar I e) := by simpa using w
  exact (pair_test se ue).mpr (mutual_reach (star_one _) se ue q i)

def ResidueInput (l : Levels R) : Prop :=
  ∀ a : R, Symm a → IsUnit a → Match a 1 → ∃ u : R, IsUnit u ∧ l.mem 1 (a - star u*u)

theorem from_pair [Finite R] {e : R} (se : Symm e) (ue : IsUnit e)
    (p : Similar (ac 1) (ac e)) (l : Levels R) (res : ResidueInput l)
    (h : IsNilpotent (2:R)) :
    Similar 1 (twin (twin e)) := by
  obtain ⟨a,sa,ua,ma,z⟩ := normalized se ue ((pair_test se ue).mp p)
  obtain ⟨u,hu,p⟩ := res a sa ua ma
  exact (four_dyadic l h sa ua ma hu p).trans ((z.both z).both (z.both z))

end FourCopies
