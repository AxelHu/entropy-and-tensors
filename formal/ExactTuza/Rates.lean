import ExactTuza.Rivals

/-! The total cost of exterior short sides at the chosen sampling rate is small compared to the cost of the prescribed b+1 vertices. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def cone (a b : ℕ) := (a+b)*(b+1)^2

lemma cone_ge (a b : ℕ) : a ≤ cone a b :=
  (Nat.le_add_right a b).trans (Nat.le_mul_of_pos_right _ (by positivity))

variable {p : ℝ}

lemma rival_rate (s : Sys ι V a b) (ht : #T=b+1) (hp : 0 ≤ p)
    (hr : (cone a b:ℝ)*p ≤ 1) :
    (∑ i ∈ s.rivals T, p^#(T ∪ s.Q i)) ≤ (b:ℝ)*(cone a b*p)*p^(b+1) := by
  let F := s.rivals T
  let g := s.extra T
  have he : ∀ i ∈ F, g i ∈ Icc 1 b := fun _ hi => extra_range hi
  have hf (ℓ) (hl : ℓ ∈ Icc 1 b) :
      (∑ i ∈ F with g i = ℓ, p^#(T ∪ s.Q i)) ≤ (cone a b:ℝ)*p * p^(b+1) := by
    have hc : (↑(#(F.filter (fun i => g i = ℓ))):ℝ) ≤ (cone a b:ℝ)^ℓ := by
      exact_mod_cast s.rival_count ht hl
    have hh := pow_le_of_le_one (mul_nonneg (Nat.cast_nonneg (cone a b)) hp) hr
      (show ℓ ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hl).1)
    calc
      _ = ∑ _ ∈ F.filter (fun i => g i = ℓ), p^((b+1)+ℓ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [s.union_extra,ht,show s.extra T i=ℓ from (mem_filter.mp hi).2]
      _ = ↑(#(F.filter (fun i => g i = ℓ))) * p^ℓ * p^(b+1) := by
        rw [sum_const,nsmul_eq_mul,pow_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hp _)).trans ?_
        rwa [← mul_pow]
  have h := sum_le_sum hf
  rw [sum_fiberwise_of_maps_to he,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
    ← mul_assoc] at h
  exact h

lemma internal_rate (hi : i ∈ s.I) (hx : x ∈ s.B i) (hp : 0 ≤ p) :
    (∑ y ∈ (s.B i).erase x, p^#(insert y (insert x (s.Q i)))) ≤
      (cone a b:ℝ)*p*p^(b+1) := by
  have he (y) (hy : y ∈ (s.B i).erase x) :
      p^#(insert y (insert x (s.Q i))) = p^(b+1+1) := by
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    have h : y ∉ insert x (s.Q i) := by simp [hn,miss hi hy]
    rw [card_insert_of_notMem h,card_insert_of_notMem (miss hi hx),s.width _ hi]
  have hc : (↑(#((s.B i).erase x)):ℝ) ≤ cone a b := by
    exact_mod_cast (card_le_card (erase_subset x (s.B i))).trans ((s.lim _ hi).trans (cone_ge a b))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,pow_succ,mul_comm (p^_) p,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp) (by positivity)

end Sys

end ExactTuza
