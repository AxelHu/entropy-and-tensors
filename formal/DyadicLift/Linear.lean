import DyadicLift.Lift

/-! The first and all higher correction maps on ideal quotients.
The quotients need not be elementary abelian. -/
namespace DyadicLift.Seed
variable {R : Type*} [Ring R] [StarRing R]
variable {K : Seed R} {n m : ℕ} {D y x z : R}

theorem increment_add (a : K.At n x) (b : K.At n z) (p : 1 ≤ n) :
    K.SymAt (n+1) (inc (x+z) - (inc x+inc z)) := by
  have e : inc (x+z) - (inc x+inc z) = tr (star x*z) := by
    simp only [inc,tr,star_add,star_mul,star_star]
    noncomm_ring
  rw [e]
  exact (a.starred.mul b).symm.shrink (by omega)

theorem increment_deep (h : K.Refined) (a : K.At n x) (p : 2 ≤ n) :
    K.SymAt n (inc x) :=
  a.symm.add ((norm h a (by omega)).shrink (by omega))

theorem increment_mod (h : K.Refined) (a : K.At n x) (b : K.At (n+1) (z-x))
    (p : 1 ≤ n) : K.SymAt (n+1) (inc z-inc x) := by
  have u := increment_add a (b.shrink (m:=n) (by omega)) p
  rw [add_sub_cancel] at u
  have t := u.add (increment_deep h b (by omega))
  rw [show inc z-(inc x+inc (z-x))+inc (z-x)=inc z-inc x by abel] at t
  exact t

theorem err_linear (a : K.At n x) (p : 1 ≤ n)
    (b : K.SymAt 0 (err D y)) (c : K.At 1 (err D y)) :
    K.SymAt (n+1) (err D (y*(1+x)) - (err D y+inc x)) := by
  rw [shift _ _ _ b.starred,show ∀ v w z : R, v+w+z-v=w+z from by intros;abel]
  exact ((c.mul a).symm.shrink (by omega)).add ((b.sand a).shrink (by omega))

lemma transport {u v : R} (e : K.SymAt n (u-v)) :
    K.SymAt n u ↔ K.SymAt n v := by
  constructor
  · intro a
    simpa only [sub_sub_cancel] using a.sub e
  · intro a
    simpa only [sub_add_cancel] using e.add a

theorem first_test (a : K.At 1 x) (b : K.SymAt 0 (err D y)) (c : K.At 1 (err D y)) :
    K.SymAt 2 (err D (y*(1+x))) ↔ K.SymAt 2 (err D y+inc x) :=
  transport (err_linear a le_rfl b c)

theorem layer_test (h : K.Refined) (endAt : K.Ends m) (a : K.At n x) (p : 2 ≤ n) :
    (∃ z, K.At (n+1) z ∧ err 1 ((1+x)*(1+z))=0) ↔ K.SymAt (n+1) (inc x) := by
  have d : err 1 (1+x) = inc x := by
    simp only [err,inc,tr,star_one,star_add]
    noncomm_ring
  rw [← d]
  refine ⟨?_,lift h endAt (by omega)⟩
  rintro ⟨z,b,c⟩
  have g : K.SymAt n (err 1 (1+x)) := d.symm ▸ increment_deep h a p
  have f := err_linear b (by omega) (g.shrink (by omega)) (g.atDepth.shrink (by omega))
  rw [c,zero_sub] at f
  have w := (f.neg.shrink (m:=n+1) (by omega)).sub (increment_deep h b (by omega))
  simpa only [neg_neg,add_sub_cancel_right] using w

end DyadicLift.Seed
