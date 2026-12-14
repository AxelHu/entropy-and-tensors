import QuotientBaer.Basics

/-! If the first projection contains the second then vertical errors
propagate horizontally. A bad step would allow arbitrarily many factors
of a fixed nonunit in a nonzero stalk element. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


def vertical (U : Submodule R (R × R)) : Ideal R :=
  U.comap (LinearMap.inr R R R)

def Out (m I : Ideal R) (x : R) : Prop := ∀ s, s*x ∈ I → s ∈ m

def Wide (U : Submodule R (R × R)) : Prop := ∀ z ∈ U, ∃ b, (z.2,b) ∈ U

lemma ratio (l : ChainAt m) {x y : R} (u : Out m I y) (v : x ∈ I) :
    ∃ s ∉ m, ∃ a ∈ m, s*x = a*y := by
  rcases l x y with ⟨s,t,r,q⟩|⟨s,t,r,q⟩
  · exact (t (u _ (by rw [q];exact I.mul_mem_right _ v))).elim
  exact ⟨s,t,r,u _ (by rw [mul_comm,←q];exact I.mul_mem_left _ v),q.trans (mul_comm y r)⟩

structure Back (m : Ideal R) (U : Submodule R (R × R)) (a x y : R) : Prop where
  row : (x,y) ∈ U
  out : Out m (vertical U) y
  relates : ∃ u ∉ m, ∃ w : R, u*x = a*w*y

variable {x y : R}
lemma Back.step (hm : m.IsPrime) (l : ChainAt m) (g : Wide U) (h : Back m U a x y) :
    ∃ z, Back m U a y z := by
  obtain ⟨u,hu,w,t⟩ := h.relates
  obtain ⟨z,hz⟩ : ∃ z, (y,z) ∈ U := g _ h.row
  have d : u*y-a*w*z ∈ vertical U := by
    have r := U.sub_mem (U.smul_mem u h.row) (U.smul_mem (a*w) hz)
    change (u*x - a*w*y,u*y-a*w*z) ∈ U at r
    rw [t,sub_self] at r
    exact r
  obtain ⟨s,hs,c,hc,sc⟩ := ratio l h.out d
  have p : s*u-c ∉ m := fun e => hm.mul_notMem hs hu (by simpa using m.add_mem e hc)
  have q : (s*u-c)*y=a*(s*w)*z := by
    linear_combination sc
  refine ⟨z,hz,?_,s*u-c,p,s*w,q⟩
  intro r hr
  have i : (r*(s*u-c))*y ∈ vertical U := by
    rw [mul_assoc,q,mul_left_comm r]
    exact (vertical U).mul_mem_left _ hr
  exact (hm.mem_or_mem (h.out _ i)).resolve_right p

lemma Back.down (hm : m.IsPrime) (l : ChainAt m) (g : Wide U) (h : Back m U a x y)
    (n : ℕ) (r : R) (e : r*a^n = 0) : ∃ s ∉ m, s*r*y=0 := by
  induction n generalizing x y r with
  | zero =>
    simp at e
    exact ⟨1,hm.one_notMem,by simp [e]⟩
  | succ n ih =>
    obtain ⟨z,k⟩ := h.step hm l g
    obtain ⟨s,ns,es⟩ := ih k (r*a) (by rw [mul_assoc,←pow_succ'];exact e)
    obtain ⟨u,nu,w,q⟩ := k.relates
    refine ⟨s*u,hm.mul_notMem ns nu,?_⟩
    calc
      s*u*r*y = (s*r)*(u*y) := by ring
      _ = w*(s*(r*a)*z) := by rw [q];ring
      _ = 0 := by rw [es,mul_zero]

lemma Wide.consistent (g : Wide U) (l : Arithmetic R) (d : RegularPowers R) :
    Consistent (vertical U) U := by
  rintro ⟨x,y⟩ h r
  by_contra n
  let K := Submodule.comap (LinearMap.toSpanSingleton R R y) (vertical U)
  have w : K ≠ ⊤ := by
    intro k
    have u : (1:R)*y ∈ vertical U := (show (1:R) ∈ K by rw [k];trivial)
    rw [one_mul] at u
    exact n u
  obtain ⟨m,hm,t⟩ := Ideal.exists_le_maximal _ w
  have c : Out m (vertical U) y := fun _ b => t b
  obtain ⟨s,ns,a,ha,k⟩ := ratio (l m hm) c r
  have p : Back m U a x y := ⟨h,c,s,ns,1,by rw [mul_one];exact k⟩
  obtain ⟨u,hu,k,q⟩ := kill_pow d hm.isPrime ha
  obtain ⟨v,hv,z⟩ := p.down hm.isPrime (l m hm) g k u q
  exact hm.isPrime.mul_notMem hv hu.1 (c _ (by rw [z];exact Ideal.zero_mem _))

end
end QuotientBaer
