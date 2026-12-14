import FourCopies.Polish

/-! Exact lifting for trace-form errors symmetrized inside the first layer. -/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

theorem correct_trace (l : Levels R) (g a : R)
    (ha : l.mem 1 a) (unit : IsUnit (tr g)) :
    Similar (tr g) (tr g + tr a) := by
  obtain ⟨u,hu⟩ := unit.exists_right_inv
  obtain ⟨x,hx⟩ := l.correction ha u g
  have e : tr g * x = a - star x * g * x := by
    conv_lhs => rhs; rw [hx]
    rw [← mul_assoc,hu,one_mul]
  have ee : tr (tr g * x) = tr a - star x * tr g * x := by
    rw [e,← tr_sandwich]
    simp only [tr,star_sub]
    abel
  have hs : star (tr g) = tr g := sym_tr g
  refine ⟨1+x,?_⟩
  calc
    _ = tr g + (tr (tr g * x) + star x * tr g * x) := by
          rw [show tr (tr g * x) = tr g * x + star x * tr g from by
            change tr g * x + star (tr g * x) = _
            rw [star_mul,hs]]
          rw [star_add,star_one]
          noncomm_ring
    _ = _ := by rw [ee]; abel

theorem lift_trace (l : Levels R) (g a u : R)
    (ha : l.mem 1 a) (unit : IsUnit (tr g)) (hu : IsUnit u) :
    Similar (tr g) (star u * tr g * u + tr a) := by
  have e := tr_sandwich g u
  have um : IsUnit (tr (star u * g * u)) := by rw [e]; exact (hu.star.mul unit).mul hu
  have p := correct_trace l _ a ha um
  rw [e] at p
  exact Similar.trans ⟨u,rfl⟩ p

end FourCopies
