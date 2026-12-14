import FourCopies.Silence
import FourCopies.Trace

/-!
The trace-module order is spectral support dominance.
This file proves the implication used for cancellation in ring coordinates.
-/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

def weight (a x : R) := star x * a * x

theorem difference {a : R} (sa : Symm a) (z x : R) :
    diff (weight a) z x = tr (star z * a * x) := by
  unfold Symm at sa
  simp only [diff,weight,tr,star_mul,star_star,star_add,sa]
  noncomm_ring

theorem quadratic {a : R} (sa : Symm a) : Quad (weight a) := by
  intro z x y
  rw [difference sa,difference sa,difference sa,mul_add]
  simp only [tr,star_add]
  abel

theorem universal_rad {c : AddChar R ℂ} {d z : R} (sd : Symm d) (ud : IsUnit d)
    (p : Rad (weight d) c z) (w : R) : c (tr (star z*w)) = 1 := by
  obtain ⟨v,hv⟩ := ud.exists_right_inv
  have e := p (v*w)
  rwa [difference sd,mul_assoc,← mul_assoc d,hv,one_mul] at e

theorem dominated {a d : R} (sa : Symm a) (sd : Symm d) (ud : IsUnit d)
    (p : Reach d a) {c : AddChar R ℂ} (g : Silent (weight a) c) :
    Silent (weight d) c := by
  obtain ⟨u,hu⟩ := p
  intro z r
  have rad : Rad (weight a) c (u*z) := by
    intro x
    rw [difference sa,star_mul,mul_assoc,mul_assoc]
    exact universal_rad sd ud r _
  have t := g _ rad
  obtain ⟨w,e⟩ := hu.sandwich z
  have q : c (tr w) = 1 := by
    obtain ⟨v,hv⟩ := hu
    have b : tr w = tr (star z * v * z) := by
      rw [tr_sandwich]
      rw [hv] at e
      simp only [mul_add,add_mul] at e
      exact (add_left_cancel e).symm
    rw [b,mul_assoc]
    exact universal_rad sd ud r _
  unfold weight at *
  rw [e,AddChar.map_add_eq_mul,q,mul_one]
  simpa only [star_mul,mul_assoc] using t

theorem ring_cancel [Finite R] {a b d : R} (sa : Symm a) (sb : Symm b)
    (sd : Symm d) (ud : IsUnit d) (p : Reach d a) (q : Reach d b)
    (e : R × R ≃ R × R) (h : ∀ v,
       weight d v.1 + weight b v.2 = weight d (e v).1 + weight a (e v).2) :
    Similar a b := by
  letI := Fintype.ofFinite R
  obtain ⟨x,hx⟩ := cancel_probe (weight d) (weight b) (weight a) (quadratic sd)
      (fun _ g => dominated sb sd ud q (silent_of_nonzero g))
      (fun _ g => dominated sa sd ud p (silent_of_nonzero g)) e h 1
  exact ⟨x,by simpa [weight] using hx⟩

end FourCopies
