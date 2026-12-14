import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Ring

/-!
Finite Fourier probes: separation of value sets, and the exact
zero test for quadratic maps. We use all characters of the additive
target; no choice of nondegenerate scalar pairing is necessary.
-/
namespace FourCopies
open Finset

variable {A X Y : Type*} [AddCommGroup A] [Fintype X] [Fintype Y]

noncomputable def freq (q : X → A) (c : AddChar A ℂ) := ∑ x, c (q x)

theorem freq_sum (q : X → A) (r : Y → A) (c : AddChar A ℂ) :
    freq (fun x : X × Y => q x.1 + r x.2) c = freq q c * freq r c := by
  simp [freq,Fintype.sum_prod_type,AddChar.map_add_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]

theorem freq_equiv {q : X → A} {r : Y → A} (e : X ≃ Y) (h : ∀ x, q x = r (e x))
    (c : AddChar A ℂ) : freq q c = freq r c := by
  unfold freq
  simp only [h]
  exact e.sum_comp (fun y => c (r y))

theorem invert [Fintype A] [DecidableEq A] (q : X → A) (v : A) :
    ∑ c : AddChar A ℂ, freq q c * c (-v) =
       ((univ.filter (fun x => q x = v)).card:ℂ) * Fintype.card A := by
  simp only [freq,sum_mul,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp only [AddChar.sum_apply_eq_ite,← sub_eq_add_neg,sub_eq_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem detect [Finite A] {q : X → A} {r : Y → A}
    (same : ∀ c, freq q c = freq r c) (x : X) : ∃ y, r y = q x := by
  classical
  letI := Fintype.ofFinite A
  have h := invert q (q x)
  simp only [same] at h
  rw [invert] at h
  have good : (univ.filter (fun t => q t = q x)).card ≠ 0 :=
    card_ne_zero.mpr ⟨x,by simp⟩
  have nonzero : (univ.filter (fun t => r t = q x)).card ≠ 0 := by
    intro z
    rw [z,Nat.cast_zero,zero_mul] at h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr good)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h.symm
  obtain ⟨y,hy⟩ := card_ne_zero.mp nonzero
  exact ⟨y,(mem_filter.mp hy).2⟩

variable [AddCommGroup X]

def diff (q : X → A) (z x : X) := q (z+x) - q z - q x
def Quad (q : X → A) := ∀ z x y, diff q z (x+y) = diff q z x + diff q z y
def Rad (q : X → A) (c : AddChar A ℂ) (z : X) := ∀ x, c (diff q z x) = 1
def Silent (q : X → A) (c : AddChar A ℂ) := ∀ z, Rad q c z → c (q z) = 1

omit [Fintype X] in
theorem expand (q : X → A) (c : AddChar A ℂ) (z x : X) :
    c (q (z+x)) = c (q z) * c (diff q z x) * c (q x) := by
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  unfold diff
  abel

theorem silent_of_nonzero {q : X → A} {c : AddChar A ℂ}
    (p : freq q c ≠ 0) : Silent q c := by
  intro z hz
  have a := Equiv.sum_comp (Equiv.addLeft z) (fun x => c (q x))
  change ∑ x, c (q (z+x)) = freq q c at a
  unfold Rad at hz
  simp only [expand q c z,hz,mul_one,← mul_sum] at a
  exact mul_right_cancel₀ p (a.trans (one_mul _).symm)

end FourCopies
