import DyadicLift.Depth

/-! Exact relative correction starting at the third symmetrized power. -/
namespace DyadicLift
variable {R : Type*} [Ring R] [StarRing R]
def err (D y : R) := star y*D*y-1
def inc (x : R) := tr x+star x*x

lemma cocycle (D y g : R) : err D (y*g)=star g*err D y*g+err 1 g := by
  simp only [err,star_mul]
  noncomm_ring

lemma shift (D y x : R) (s : star (err D y)=err D y) :
    err D (y*(1+x)) =
      err D y+inc x+tr (err D y*x)+star x*err D y*x := by
  rw [cocycle,inc,tr,tr,star_mul,s,star_add,star_one]
  simp only [err,star_add,star_one]
  noncomm_ring

namespace Seed
variable {K : Seed R} {n m : ℕ} {D y x : R}

lemma step (refined : K.Refined) {b : R} (target : K.SymAt 2 b)
    (h : K.SymAt n (err D y-b)) (deep : 3 ≤ n) :
    ∃ x, K.At n x ∧ K.SymAt (n+1) (err D (y*(1+x))-b) := by
  have q : K.SymAt 2 (err D y) := by
    simpa only [sub_add_cancel] using (h.shrink (m:=2) (by omega)).add target
  obtain ⟨x,hx,htr⟩ := h
  refine ⟨-x,hx.neg,?_⟩
  rw [shift _ _ _ q.starred,inc,← add_assoc,show err D y + tr (-x)=b by
    rw [show tr (-x)= -(tr x) by simp [tr,add_comm],htr]; abel,
    show ∀ c d f : R, b+c+d+f-b=c+d+f from by intros;abel]
  have a := (norm refined hx.neg (by omega)).shrink (m:=n+1) (by omega)
  have v := (q.atDepth.mul hx.neg).symm.shrink (m:=n+1) (by omega)
  exact (a.add v).add ((q.sand hx.neg).shrink (by omega))

lemma combine {z : R} (u : K.At n x) (v : K.At m z) (le : n ≤ m) :
    ∃ a, K.At n a ∧ (1+x)*(1+z)=1+a :=
  ⟨x+z+x*z,(u.plus (v.shrink le)).plus (u.rmul z),by noncomm_ring⟩

theorem move (refined : K.Refined) (endAt : K.Ends m) (deep : 3 ≤ n)
    {b : R} (target : K.SymAt 2 b) (h : K.SymAt n (err D y-b)) :
    ∃ x, K.At n x ∧ err D (y*(1+x))=b := by
  suffices ∀ j : ℕ, m ≤ n+j → ∃ x, K.At n x ∧ err D (y*(1+x))=b from
    this m (by omega)
  intro j
  induction j generalizing y n with
  | zero =>
    intro stop
    exact ⟨0,K.zeroAt _,by simpa using sub_eq_zero.mp (endAt _ (h.atDepth.shrink stop))⟩
  | succ j ih =>
    intro stop
    obtain ⟨u,a,p⟩ := step refined target h deep
    obtain ⟨v,d,q⟩ := ih (by omega) p (by omega)
    obtain ⟨w,e,wz⟩ := combine a d (by omega)
    exact ⟨_,e,by rw [← wz,← mul_assoc]; exact q⟩

theorem lift (refined : K.Refined) (endAt : K.Ends m) (deep : 3 ≤ n)
    (h : K.SymAt n (err D y)) :
    ∃ x, K.At n x ∧ err D (y*(1+x))=0 :=
  move refined endAt deep (K.symZero 2) (by rwa [sub_zero])

end Seed
end DyadicLift
