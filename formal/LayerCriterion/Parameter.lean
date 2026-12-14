import LayerCriterion.Component

/-! On the selected component the maximal ideal has one parameter. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
namespace Component
variable (c : Component m)

lemma smaller (h : ChainAt m) {p r : R} (bad : ¬ p ∣ c.e*r) :
    ∃ b ∈ m, c.e*p = r*b := by
  obtain ⟨b,hb⟩ := (c.compare h p r).resolve_left bad
  refine ⟨b,?_,hb⟩
  by_contra n
  obtain ⟨d,hd⟩ := c.full b n
  apply bad
  refine ⟨c.e*d,?_⟩
  calc
    c.e*r = (r*b)*d := by rw [hd];ring
    _ = p*(c.e*d) := by rw [← hb];ring

lemma parameter (h : ChainAt m) (hm : m.IsPrime) (d : Stops R) :
    ∃ p ∈ m, ∀ r ∈ m, p ∣ c.e * r := by
  by_cases z : ∀ r ∈ m, c.e * r = 0
  · exact ⟨0,m.zero_mem,fun r hr => by rw [z r hr]⟩
  push Not at z
  obtain ⟨a,ha,n⟩ := z
  let S := {u : R | ∃ p ∈ m, c.e * a = u*p}
  obtain ⟨u,⟨p,hp,eq⟩,k⟩ := minimal d S ⟨c.e,a,ha,rfl⟩
  refine ⟨p,hp,?_⟩
  intro r hr
  by_contra b
  obtain ⟨t,ht,e⟩ := c.smaller h b
  have s : u*t ∈ S := by
    refine ⟨r,hr,?_⟩
    calc
      c.e*a = c.e*(c.e*a) := by rw [←mul_assoc,c.idem]
      _ = u*(c.e*p) := by rw [eq];ring
      _ = u*t*r := by rw [e];ring
  obtain ⟨w,hw⟩ := k _ s (dvd_mul_right _ _)
  have out : 1-t*w ∉ m := fun l =>
    hm.one_notMem (by simpa using m.add_mem l (m.mul_mem_right w ht))
  obtain ⟨v,hv⟩ := c.full _ out
  have q : (1-t*w)*u = 0 := by
    rw [sub_mul,one_mul,mul_comm (t*w),← mul_assoc,← hw,sub_self]
  apply n
  calc
    c.e*a = c.e*(c.e*a) := by rw [←mul_assoc,c.idem]
    _ = (1-t*w)*v*(u*p) := by rw [eq,←hv]
    _ = v*p*((1-t*w)*u) := by ring
    _ = 0 := by rw [q,mul_zero]

lemma compare_power (p : R) (gp : ∀ r ∈ m, p ∣ c.e*r) (n : ℕ) (r : R)
    (bad : ¬ p^(n+1) ∣ c.e*r) : r ∣ c.e*p^n := by
  induction n generalizing r with
  | zero =>
    rw [pow_one] at bad
    rw [pow_zero,mul_one]
    exact c.full _ (fun hr => bad (gp _ hr))
  | succ n ih =>
    by_cases hr : r ∈ m
    · obtain ⟨u,hu⟩ := gp r hr
      have e : ¬ p^(n+1) ∣ c.e*u := by
        rintro ⟨a,ha⟩
        apply bad
        refine ⟨a,?_⟩
        calc
          c.e*r = c.e*(c.e*r) := by rw [←mul_assoc,c.idem]
          _ = p*(c.e*u) := by rw [hu];ring
          _ = p^(n+1+1)*a := by rw [ha,pow_succ p (n+1)];ring
      obtain ⟨a,ha⟩ := ih u e
      refine ⟨c.e*a,?_⟩
      calc
        c.e*p^(n+1) = p*(c.e*p^n) := by rw [pow_succ];ring
        _ = p*(u*a) := by rw [ha]
        _ = r*(c.e*a) := by rw [←mul_assoc,←hu];ring
    · exact dvd_mul_of_dvd_left (c.full _ hr) _

end Component

end
end LayerCriterion
