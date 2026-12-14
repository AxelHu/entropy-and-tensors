import CyclicCovers.Flux

/-! Squared coefficient masses have exactly uniform marginals, and are
supported on the prescribed sum. -/
namespace CyclicCovers
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {l : Vec I} {i : I} {m : ℕ} {f : Coef I} {k : ℤ}

def mass (l : Vec I) (f : Coef I) (a : Vec I) := (f a)^2 * rho l a

omit [DecidableEq I] in
lemma mass_nn (l : Vec I) (f : Coef I) (a : Vec I) : 0 ≤ mass l f a :=
  mul_nonneg (sq_nonneg _) (rho_pos _ _).le

def total (l : Vec I) (f : Coef I) := ∑ a ∈ box l, mass l f a
def marginal (l : Vec I) (f : Coef I) (i : I) (k : ℤ) := ∑ a ∈ slice l i k, mass l f a

lemma total_pos (h : Singlet l m f) : 0 < total l f := by
  obtain ⟨a,ha⟩ := h.nonzero
  exact sum_pos' (fun _ _ => mass_nn _ _ _)
    ⟨a,h.support ha,mul_pos (sq_pos_of_ne_zero ha) (rho_pos _ _)⟩

lemma left_mass (l : Vec I) (f : Coef I) (i : I) (k : ℤ) :
    ∑ a ∈ slice l i k, raiseTerm l f i i a = (l i-k)*marginal l f i k := by
  rw [marginal,mul_sum]
  apply sum_congr rfl
  intro a ha
  have h := (slice_iff.mp ha).2
  rw [raiseTerm,add_sub_cancel_right,Pi.add_apply,dir_eq,h,mass]
  ring

lemma right_mass (f : Coef I) (hk : 0 ≤ k) (hl : k < l i) :
    ∑ a ∈ slice l i k, lowerTerm l f i i a = (l i-k)*marginal l f i (k+1) := by
  rw [marginal,mul_sum]
  apply translate (dir i)
  · exact fun _ ha _ => slice_up ha hl
  · exact fun _ hb _ => slice_down hb hk
  · intro a ha _
    have e := (slice_iff.mp ha).2
    have h := rho_step (e.symm ▸ hk : 0 ≤ a i) (e.symm ▸ hl : a i < l i)
    rw [lowerTerm,mass,← e]
    linear_combination -(f (a+dir i))^2 * h

theorem uniform_step (h : Singlet l m f) (hk : 0 ≤ k) (hl : k < l i) :
    marginal l f i (k+1) = marginal l f i k := by
  have he := cancel_total h i k
  rw [right_mass f hk hl,left_mass] at he
  exact mul_left_cancel₀ (sub_pos.mpr hl).ne' he

theorem uniform (h : Singlet l m f) (j : ℕ) (hj : (j:ℤ) ≤ l i) :
    marginal l f i j = marginal l f i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.cast_succ,uniform_step h (by omega) (by omega),ih (by omega)]

def below (l : Vec I) (f : Coef I) (i : I) (w : ℕ) :=
  ∑ a ∈ box l, if a i < w then mass l f a else 0

lemma below_succ (l : Vec I) (f : Coef I) (i : I) (w : ℕ) :
    below l f i (w+1) = below l f i w + marginal l f i w := by
  rw [below,below,marginal,slice,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split_ifs <;> omega

lemma below_eq (h : Singlet l m f) (w : ℕ) (hw : (w:ℤ) ≤ l i + 1) :
    below l f i w = w * marginal l f i 0 := by
  induction w with
  | zero =>
    rw [below,Nat.cast_zero,zero_mul]
    apply sum_eq_zero
    exact fun a ha => if_neg (not_lt.mpr (box_iff.mp ha i).1)
  | succ w ih =>
    rw [below_succ,uniform h w (by omega),ih (by omega),Nat.cast_succ]; ring

theorem marginal_total (h : Singlet l m f) (hi : 0 ≤ l i) :
    total l f = (l i + 1) * marginal l f i 0 := by
  have eq : (((l i).toNat + 1 : ℕ) : ℤ) = l i + 1 := by omega
  have hs := below_eq h ((l i).toNat+1) eq.le
  rw [eq,below] at hs
  rw [← hs,total]
  exact sum_congr rfl fun a ha => (if_pos (by have := (box_iff.mp ha i).2; omega)).symm

lemma below_le (h : Singlet l m f) (hi : 0 ≤ l i) (w : ℕ) :
    below l f i w ≤ w * marginal l f i 0 := by
  by_cases hw : (w:ℤ) ≤ l i + 1
  · exact (below_eq h w hw).le
  have ht : below l f i w = total l f := by
    apply sum_congr rfl
    exact fun a ha => if_pos (by have := (box_iff.mp ha i).2; omega)
  rw [ht,marginal_total h hi]
  exact mul_le_mul_of_nonneg_right (by omega) (sum_nonneg fun _ _ => mass_nn _ _ _)

end CyclicCovers
