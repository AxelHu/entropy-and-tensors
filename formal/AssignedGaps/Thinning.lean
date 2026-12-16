import AssignedGaps.Counts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A lower count on every interval gives an exact schedule by rounding a lower envelope. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section

theorem round_mono {E : Times} {r C : ℝ} {R : ℤ} (hR : 1 ≤ R)
    (f : ℤ → ℝ)
    (hbound : ∀ x, r*x-C ≤ f x ∧ f x ≤ r*x)
    (hstep : ∀ x, f x ≤ f (x+1) ∧ R*(f (x+1)-f x) ≤ hit E x) :
    ∃ S : Times, S ⊆ E ∧ Fits S r (C+1) ∧ Spaced S R := by
  let S := {x : ℤ | ⌊f x⌋ < ⌊f (x+1)⌋}
  have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hsmall : ∀ x : ℤ, f (x+1)-f x ≤ hit E x := by
    intro x
    refine le_trans ?_ (hstep x).2
    exact le_mul_of_one_le_left (sub_nonneg.mpr (hstep x).1) hR'
  have hd : ∀ x : ℤ, hit S x = (⌊f (x+1)⌋:ℝ) - (⌊f x⌋:ℝ) := by
    intro x
    have hl := Int.floor_mono (hstep x).1
    have hu : ⌊f (x+1)⌋ ≤ ⌊f x⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith [hsmall x,hit_le E x])
    by_cases hx : x ∈ S
    · rw [hit_yes hx]
      change ⌊f x⌋ < ⌊f (x+1)⌋ at hx
      exact_mod_cast (show 1 = ⌊f (x+1)⌋ - ⌊f x⌋ by omega)
    · rw [hit_no hx]
      change ¬ ⌊f x⌋ < ⌊f (x+1)⌋ at hx
      exact_mod_cast (show 0 = ⌊f (x+1)⌋ - ⌊f x⌋ by omega)
  have hspan : ∀ a b : ℤ, a ≤ b → count S a b = (⌊f b⌋:ℝ)-(⌊f a⌋:ℝ) := by
    intro a b h
    unfold count
    simp_rw [hd]
    exact telescope (fun x => (⌊f x⌋:ℝ)) h
  have gap : ∀ x ∈ S, ∀ y ∈ S, x < y → R ≤ y-x := by
    intro x hx y hy hxy
    change ⌊f x⌋ < ⌊f (x+1)⌋ at hx
    change ⌊f y⌋ < ⌊f (y+1)⌋ at hy
    have hmid := cnt_nn S (x+1) y
    rw [hspan _ _ hxy] at hmid
    have hmid' : ⌊f (x+1)⌋ ≤ ⌊f y⌋ := by exact_mod_cast (sub_nonneg.mp hmid)
    have htwo : (⌊f x⌋:ℝ)+2 ≤ (⌊f (y+1)⌋:ℝ) :=
      by exact_mod_cast (show ⌊f x⌋+2 ≤ ⌊f (y+1)⌋ by omega)
    have hgt : 1 < f (y+1)-f x := by
      linarith [Int.lt_floor_add_one (f x),Int.floor_le (f (y+1))]
    have hh : R * (f (y+1)-f x) ≤ (↑(y+1:ℤ):ℝ)-x := by
      rw [← telescope f (show x ≤ y+1 by omega),Finset.mul_sum]
      exact (sum_le_sum fun i _ => (hstep i).2).trans (cnt_le E (by omega))
    have hg : (R:ℝ) < (↑(y+1:ℤ):ℝ)-x := by
      exact (lt_mul_of_one_lt_right (by linarith) hgt).trans_le hh
    have : R < y+1-x := by exact_mod_cast hg
    omega
  refine ⟨S,?_,?_,?_⟩
  · intro x hx
    by_contra he
    have hh := hsmall x
    rw [hit_no he] at hh
    exact (not_lt_of_ge (Int.floor_mono (sub_nonpos.mp hh))) hx
  · intro a b h
    rw [hspan a b h]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (f a),Int.lt_floor_add_one (f a),
      Int.floor_le (f b),Int.lt_floor_add_one (f b),(hbound a).1,
      (hbound a).2,(hbound b).1,(hbound b).2]
  · intro x hx y hy h
    rcases lt_or_gt_of_ne h with h|h
    · exact le_trans (gap x hx y hy h) (by rw [abs_sub_comm];apply le_abs_self)
    · exact (gap y hy x hx h).trans (le_abs_self _)

/-- Any sufficiently rich family of permitted times admits an exact
    density with bounded discrepancy and a prescribed internal spacing. -/
theorem thin {E : Times} {r C : ℝ} {R : ℤ} (hR : 1 ≤ R) (hr : 0 ≤ r)
    (hs : ∀ a b : ℤ, a ≤ b → r * (b - (a:ℝ)) - C ≤ count E a b / R) :
    ∃ S : Times, S ⊆ E ∧ Fits S r (C+1) ∧ Spaced S R := by
  have hRp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  let T (x : ℤ) := {z : ℝ | ∃ a ≤ x, z = r * (a:ℤ) + count E a x / R}
  let f (x : ℤ) := sInf (T x)
  have hn (x) : r*x ∈ T x := ⟨x,le_rfl,by simp⟩
  have hl (x) : ∀ z ∈ T x, r*x-C ≤ z := by
    rintro _ ⟨a,ha,rfl⟩
    linarith [hs a x ha]
  have hb (x) : BddBelow (T x) := ⟨r*x-C,hl x⟩
  have hm (x) : f x ≤ r*x := csInf_le (hb x) (hn x)
  refine round_mono hR f (fun x => ⟨le_csInf ⟨_,hn x⟩ (hl x),hm x⟩) ?_
  intro x
  have heq (a) (ha : a ≤ x) : count E a (x+1) = count E a x + hit E x := by
    rw [← cnt_add E ha (show x ≤ x+1 by omega),cnt_one]
  constructor
  · apply le_csInf ⟨_,hn (x+1)⟩
    rintro _ ⟨a,ha,rfl⟩
    rcases eq_or_lt_of_le ha with h|h
    · subst a;simp;linarith [hm x]
    · have h : a ≤ x := by omega
      have hu : f x ≤ r*a + count E a x/R :=
        csInf_le (hb x) ⟨a,h,rfl⟩
      rw [heq _ h,add_div];linarith [div_nonneg (hit_nn E x) hRp.le]
  · have hu : f (x+1) - hit E x/R ≤ f x := by
      apply le_csInf ⟨_,hn x⟩
      rintro _ ⟨a,ha,rfl⟩
      have hh : f (x+1) ≤ r*a + count E a (x+1)/R :=
          csInf_le (hb (x+1)) ⟨a,by omega,rfl⟩
      rw [heq _ ha,add_div] at hh;linarith
    rw [mul_comm,← le_div_iff₀ hRp]
    linarith
end

end AssignedGaps
