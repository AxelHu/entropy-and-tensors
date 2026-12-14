import CountableCorner.Tree
import CountableCorner.Dust

/-! Only finitely many non-field stalks can survive. -/
namespace CountableCorner
open LayerCriterion
noncomputable section
variable {R : Type*} [CommRing R]

lemma last_pow {x : R} (h : x ≠ 0) (k : ℕ) (z : x^(k+1)=0) :
    ∃ i, x^(i+1) ≠ 0 ∧ x^(i+1) * x^(i+1) = 0 := by
  induction k with
  | zero => simp [h] at z
  | succ k ih =>
    by_cases p : x^(k+1) = 0
    · exact ih p
    exact ⟨k,p,by rw [←pow_add,show k+1+(k+1)=k+1+1+k by omega,pow_add _ (k+1+1),z,zero_mul]⟩

lemma nilspot (d : RegularPowers R) {m : Ideal R} (hm : m.IsPrime) (h : ¬FieldAt m)
    {e : R} (l : Off m e) : ∃ a : R, e*a=a ∧ a*a=0 ∧ a≠0 := by
  unfold FieldAt at h
  push Not at h
  obtain ⟨x,hx,k⟩ := h
  obtain ⟨f,hf,i,p⟩ := kill_pow d hm hx
  let y := e*(f*x)
  have ey : e*y=y := by unfold y;rw [←mul_assoc,l.2]
  have hy : y ≠ 0 := fun z => k ⟨e*f,hm.mul_notMem l.1 hf.1,by rw [mul_assoc];exact z⟩
  have z : y^(i+1) = 0 := by
    rw [pow_succ',show y = e*(f*x) from rfl,mul_pow,mul_pow]
    calc
      _ = e^(i+1)*x*(f^i)*(f*x^i) := by ring
      _ = 0 := by rw [p,mul_zero]
  obtain ⟨j,n,r⟩ := last_pow hy i z
  exact ⟨y^(j+1),by rw [pow_succ',←mul_assoc,ey],r,n⟩

def Bad (R : Type*) [CommRing R] := patchSet (fun m : Ideal R => ¬FieldAt m) 1

theorem finite_bad (d : RegularPowers R)
    (H : ∀ e a : ℕ → R, SplitImage (fun _ : Bool => q (Dust.rows e a))) :
    (Bad R).Finite := by
  by_contra h
  obtain ⟨e,w,u⟩ := disjoint _ d h
  choose m hm j n using (fun i => show ∃ m : Ideal R, m.IsMaximal ∧ ¬FieldAt m ∧ e i ∉ m from u i)
  choose a ea sq ne using fun i => nilspot d (hm i).isPrime (j i) ⟨n i,w.square i⟩
  have t (i k : ℕ) (l : i ≠ k) : e i * a k = 0 := by
    rw [←ea k,←mul_assoc,w.disj _ _ l,zero_mul]
  exact Dust.fails e a ea t w.square sq ne (H _ _)

end
end CountableCorner
