import DyadicLift.Depth

/-! A one-object version of the relative trace refinement.
The augmentation has a central self-adjoint section. -/
namespace DyadicLift
variable {R : Type*} [Ring R] [StarRing R]

structure Project (R : Type*) [Ring R] [StarRing R] where
  π : R →+* R
  fixed : ∀ x, star (π x)=π x
  center : ∀ x y, π x*y=y*π x
  adj : ∀ x, π (star x)=π x
  idem : ∀ x, π (π x)=π x

namespace Project
variable (p : Project R)
def pass (x : R) : Prop := ∃ a, p.π a=0 ∧ tr a=star x*x-p.π x*p.π x

theorem unitary {x : R} (u : star x*x=1) (a : p.π x=1) : p.pass x := by
  exact ⟨0,by simp,by simp [tr,u,a]⟩

theorem add {x y : R} (hx : p.pass x) (hy : p.pass y) : p.pass (x+y) := by
  obtain ⟨a,ha,e⟩ := hx
  obtain ⟨b,hb,f⟩ := hy
  refine ⟨a+b+(star x*y-p.π x*p.π y),?_,?_⟩
  · simp [p.idem,p.adj,ha,hb]
  · rw [tr_add,tr_add,e,f]
    simp only [tr,map_add,star_add,star_sub,star_star,star_mul,p.fixed]
    noncomm_ring

theorem mul {x y : R} (hx : p.pass x) (hy : p.pass y) : p.pass (y*x) := by
  obtain ⟨a,ha,e⟩ := hx
  obtain ⟨b,hb,f⟩ := hy
  refine ⟨star x*b*x+star (p.π y)*a*p.π y,?_,?_⟩
  · simp [ha,hb]
  · rw [tr_add,tr_sand,tr_sand,e,f,p.fixed,map_mul,star_mul]
    have z (u v : R) : p.π y * (u*v) * p.π y = u*(p.π y*p.π y)*v := by
      rw [← mul_assoc,p.center y u,mul_assoc _ v,← p.center y v]
      simp only [mul_assoc]
    rw [mul_sub,sub_mul,mul_sub,sub_mul,z,z]
    rw [show p.π y * p.π x * (p.π y * p.π x) = p.π x*(p.π y*p.π y)*p.π x by
      exact (congrArg (fun w => w*(p.π y*p.π x)) (p.center y (p.π x))).trans
        (by simp only [mul_assoc])]
    noncomm_ring

end Project

theorem reduced_double {K : Seed R} {f x : R} (a : K.At 1 (f+f)) (h : f*x=x) :
    K.SymAt 1 (tr (tr x)) := by
  have t := (a.rmul x).symm
  rw [add_mul,h,tr_add] at t
  change K.SymAt 1 (tr x+star (tr x))
  rwa [tr_star]

end DyadicLift
