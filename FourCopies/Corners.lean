import FourCopies.Artin
import FourCopies.Polish

/-! The two scalar corrections for the exceptional dyadic corner. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

omit [StarRing R] in
theorem unit_three (h : IsNilpotent (2:R)) : IsUnit (3:R) := by
  have u := h.neg.isUnit_one_sub
  rwa [show 1 - -(2:R) = 3 by norm_num] at u

omit [StarRing R] in
theorem unit_complement (h : IsNilpotent (2:R)) (e : R) :
    IsUnit (1-4*e) := by
  have hn : IsNilpotent (4:R) := by
    rw [show (4:R) = 2*2 by norm_num]
    exact (Commute.refl _).isNilpotent_mul_right h
  exact ((Commute.ofNat_left 4 e).isNilpotent_mul_right hn).isUnit_one_sub

theorem inverse_symm {a b : R} (ha : Symm a) (hab : a*b=1) :
    Symm b := by
  unfold Symm at *
  have e := congrArg star hab
  rw [star_mul,ha,star_one] at e
  rw [← mul_one (star b),← hab,← mul_assoc,e,one_mul]

theorem lower_value (h : IsNilpotent (2:R)) {e : R} (m : Match e 1) :
    ∃ t, 1 - 3*tr t + 12*star t*t = e := by
  obtain ⟨a,rfl⟩ := m
  obtain ⟨u,hu⟩ := (unit_three h).exists_right_inv
  obtain ⟨t,ht⟩ := dyadic_fixed h (-(u*a)) 0 1
  simp only [zero_mul,zero_add,mul_one] at ht
  have b : 3*t = -a+6*star t*t := by
    conv_lhs => rhs; rw [ht]
    rw [mul_add,mul_neg,← mul_assoc,hu,one_mul]
    noncomm_ring
  have c := congrArg star b
  simp only [star_mul,star_add,star_neg,star_star,star_ofNat] at c
  refine ⟨t,?_⟩
  calc
    _ = 1 - (3*t + star t*3) + 12*star t*t := by unfold tr; noncomm_ring
    _ = _ := by rw [b,c]; unfold tr; noncomm_ring

theorem art_shift {v c : R} (p : Art v) (hc : Match c 1) :
    ∃ w a, Symm w ∧ v = w - w*c*w + tr a := by
  obtain ⟨w,hw,z,hz⟩ := p
  obtain ⟨t,rfl⟩ := hc
  refine ⟨w,z+w*t*w,hw,?_⟩
  unfold Symm at hw
  rw [hz]
  simp only [tr,star_add,star_mul,hw]
  noncomm_ring

theorem upper_value (h : IsNilpotent (2:R))
    {v c : R} (p : Art v) (hc : Match c 1) (sc : Symm c) :
    ∃ y, tr y - star y*c*y = 4*v := by
  obtain ⟨w,a,hw,ha⟩ := art_shift p hc
  obtain ⟨z,hz⟩ := dyadic_fixed h a (w*c) c
  unfold Symm at hw sc
  have m : tr z = tr a + 2*(tr (w*c*z)+2*star z*c*z) := by
    conv_lhs => rhs; rw [hz]
    simp only [tr,star_add,star_mul,hw,sc,star_star,star_ofNat]
    noncomm_ring
  refine ⟨2*w+4*z,?_⟩
  calc
    _ = 4*(w-w*c*w + tr z - 2*(tr (w*c*z)+2*star z*c*z)) := by
      simp only [tr,star_add,star_mul,hw,sc,star_ofNat]
      noncomm_ring
    _ = _ := by rw [m,ha]; noncomm_ring

theorem top_shift [Finite R] (h : IsNilpotent (2:R)) {e b : R}
    (se : Symm e) (m : Match e 1) (l : b*e = 1) :
    ∃ s, 4 + tr ((1-4*e)*s) - star s * e * ((1-4*e)*s) = 4*b := by
  obtain ⟨f,hf⟩ := (unit_complement h e).exists_right_inv
  unfold Symm at se
  have sa : Symm (1-4*e) := by
    simp only [Symm,star_sub,star_one,star_mul,star_ofNat,se]
    noncomm_ring
  have sf : star f = f := inverse_symm sa hf
  have eq : f*e = e + 4*e*f*e := by
    have h' : f-4*e*f=1 := by rwa [sub_mul,one_mul] at hf
    calc
      _ = (f-4*e*f)*e + 4*e*f*e := by noncomm_ring
      _ = _ := by rw [h',one_mul]
  have sc : Symm (f*e) := by
    rw [eq]
    simp only [Symm,star_add,star_mul,sf,se,star_ofNat]
    noncomm_ring
  have mc : Match (f*e) e := by
    refine ⟨2*e*f*e,?_⟩
    rw [eq]
    simp only [tr,star_mul,star_ofNat,se,sf]
    noncomm_ring
  obtain ⟨y,hy⟩ := upper_value h (inverse_art m l) (mc.trans m) sc
  refine ⟨f*y,?_⟩
  rw [← mul_assoc,hf,one_mul,star_mul,sf,mul_assoc (star y) f e,add_sub_assoc,hy,mul_sub,mul_one]
  abel

end FourCopies
