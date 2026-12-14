import QuotientBaer.Descent
import QuotientBaer.Separate
import QuotientBaer.Power

/-! Orient a relation plane on a clopen, then solve for its slope. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

def Incl (e : R) (U : Submodule R (R × R)) := ∀ z ∈ U, ∃ b, (e*z.2,b) ∈ U

lemma Incl.wide (i : Incl e U) (p : e*e=e) :
    Wide (U.map (e • LinearMap.id)) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨b,hb⟩ := i z hz
  refine ⟨e*b,(e*z.2,b),hb,?_⟩
  change (e*(e*z.2),e*b) = (e*z.2,e*b)
  rw [←mul_assoc,p]

lemma Solves.orient (h : Solves R κ) (k : ℵ₀ ≤ κ) (q : Size U κ)
    (p : e*e=e) (i : Incl e U) : ∃ t, Profile.Hits U (e,e*t) := by
  let P := e • (LinearMap.id : Module.End R (R × R))
  let W := U.map P
  have w : Wide W := i.wide p
  have l : W ≤ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact U.smul_mem e hz
  obtain ⟨t,s⟩ := h _ _ (image_size q P) (w.consistent (h.arithmetic k) (h.powers k))
  have d (x y : R) (r : (x,y) ∈ W) : (x,x*t) ∈ U := by
    have a : (0,y-x*t) ∈ W := s _ r
    have b := W.sub_mem r a
    change (x-0,y-(y-x*t)) ∈ W at b
    rw [sub_zero,sub_sub_cancel] at b
    exact l b
  refine ⟨t,?_⟩
  intro z hz
  have r : (e*z.1,e*z.2) ∈ W := ⟨z,hz,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, (e*z.2,b) ∈ W := w _ r
  change (z.1*e,z.1*(e*t)) ∈ U ∧ (z.2*e,z.2*(e*t)) ∈ U
  rw [←mul_assoc,←mul_assoc,mul_comm z.1 e,mul_comm z.2 e]
  exact ⟨d _ _ r,d _ _ hb⟩

lemma Solves.plane (h : Solves R κ) (k : ℵ₀ ≤ κ) : Plane R κ := by
  intro U q m hm
  let p := LinearMap.fst R R R
  let r := LinearMap.snd R R R
  obtain ⟨t,a,b⟩ := h.separate k (image_size q p) (image_size q r)
  by_cases u : t ∈ m
  · obtain ⟨e,ne,d,hd⟩ := patch (h.powers k) hm.isPrime (minus hm.isPrime u)
    have y : Incl e U := by
      intro z hz
      obtain ⟨x,hx,l⟩ := b z.2 (show z.2 ∈ U.map r from ⟨z,hz,rfl⟩)
      change x.1=(1-t)*z.2 at l
      refine ⟨d*x.2,?_⟩
      have g := U.smul_mem d hx
      change (d*x.1,d*x.2) ∈ U at g
      rw [l,←mul_assoc,mul_comm d _,←hd] at g
      exact g
    obtain ⟨v,z⟩ := h.orient k q ne.2 y
    exact ⟨_,Or.inl ne.1,z⟩
  obtain ⟨e,ne,d,hd⟩ := patch (h.powers k) hm.isPrime u
  let D : (R × R) →ₗ[R] R × R :=
    (LinearMap.snd R R R).prod (LinearMap.fst R R R)
  have y : Incl e (U.map D) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,l⟩ := a z.1 (show z.1 ∈ U.map p from ⟨z,hz,rfl⟩)
    change x.2=t*z.1 at l
    refine ⟨d*x.1,d • x,U.smul_mem d hx,?_⟩
    change (d*x.2,d*x.1)=(e*z.1,d*x.1)
    rw [l,←mul_assoc,mul_comm d _,←hd]
  obtain ⟨v,z⟩ := h.orient k (image_size q D) ne.2 y
  have flip (p : R × R) (l : p ∈ U.map D) : (p.2,p.1) ∈ U := by
    obtain ⟨w,j,rfl⟩ := l
    exact j
  refine ⟨(e*v,e),Or.inr ne.1,?_⟩
  intro x hx
  have b := z (D x) ⟨x,hx,rfl⟩
  exact ⟨flip _ b.2,flip _ b.1⟩

end
end QuotientBaer
