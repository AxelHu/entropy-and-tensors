import DigitTPP.Cycle
import Mathlib.Data.Finset.Max

/-! Small signed carries, within and between blocks. -/
namespace DigitTPP

def Box (q d : ℤ) := -(2*(q-1)) < d ∧ d < 2*(q-1)
def Small (c : ℤ) := -1 ≤ c ∧ c ≤ 1
def pack (q x y z : ℤ) := x + q * (y + q*z)

variable {q x y z c c' : ℤ}

lemma packed (h : 1 < q) (a : Box q x) (b : Box q y) (d : Box q z) :
    Box (q^3) (pack q x y z) := by
  have hq : 0 < q := by omega
  unfold Box pack
  constructor
  · linarith only [a.1, mul_lt_mul_of_pos_left b.1 hq, mul_lt_mul_of_pos_left d.1
      (pow_pos hq 2)]
  · linarith only [a.2, mul_lt_mul_of_pos_left b.2 hq, mul_lt_mul_of_pos_left d.2
      (pow_pos hq 2)]

lemma bounded_carry {r : ℕ} [NeZero r] (hq : 1 < q) {d c : Cyc r → ℤ}
    (hd : ∀ t, Box q (d t)) (e : ∀ t, d t + c t = q * c (t*jump r)) :
    ∀ t, Small (c t) := by
  have hj : 0 < q-1 := by omega
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have hi : c u < 2 := by
    let t := u * (jump r)⁻¹
    have m := e t
    rw [show t * jump r = u from inv_mul_cancel_right _ _] at m
    apply lt_of_mul_lt_mul_left _ hj.le
    linarith only [m,hu t (Finset.mem_univ t),(hd t).2]
  have lo : -2 < c v := by
    let t := v * (jump r)⁻¹
    have m := e t
    rw [show t * jump r = v from inv_mul_cancel_right _ _] at m
    apply lt_of_mul_lt_mul_left _ hj.le
    linarith only [m,hv t (Finset.mem_univ t),(hd t).1]
  intro t
  have := hu t (Finset.mem_univ t)
  have := hv t (Finset.mem_univ t)
  unfold Small
  omega

lemma digit (h : 1 < q) (a : Box q x) (hc : Small c) (e : x+c=q*c') : Small c' := by
  have hq : 0 < q := by omega
  have hi : c' < 2 := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [e,hc.2,a.2]
  have lo : -2 < c' := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [e,hc.1,a.1]
  unfold Small
  omega

lemma unpack (h : 1 < q) (a : Box q x) (b : Box q y)
    (hc : Small c) (e : pack q x y z+c=q^3*c') :
    ∃ i j : ℤ, Small i ∧ Small j ∧ x+c=q*i ∧ y+i=q*j ∧ z+j=q*c' := by
  let j := q*c'-z
  let i := q*j-y
  have e₁ : x+c=q*i := by
    unfold pack at e; unfold i j; linarith only [e]
  have e₂ : y+i=q*j := by unfold i; ring
  have e₃ : z+j=q*c' := by unfold j; ring
  have hi := digit h a hc e₁
  exact ⟨i,j,hi,digit h b hi e₂,e₁,e₂,e₃⟩

end DigitTPP
