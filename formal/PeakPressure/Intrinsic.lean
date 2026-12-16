import PeakPressure.Real

/-! The horizontal exponent is intrinsic: two-sided packing bounds at every real depth. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable {K : Set (ℝ × ℝ)} {d C t : ℝ}

theorem profiled (h : profile K d C) {P : Finset (ℝ × ℝ)} (ht : 0 ≤ t)
    (hp : thin P t) (hK : ∀ p ∈ P, p ∈ K) :
    (P.card:ℝ) ≤ C * dy (d*t) := by
  classical
  obtain ⟨F,h₁,h₂⟩ := h t ht
  have h₃ : ∀ p ∈ P, ∃ x ∈ F, |p.1-x| ≤ dy (-t)/2 := fun p hm => h₂ p (hK p hm)
  choose! f hf hg using h₃
  refine (Nat.cast_le.mpr (card_le_card_of_injOn f (fun p hm => hf p hm) ?_)).trans h₁
  intro p hm q hn he
  have hq := hg q hn
  rw [← he] at hq
  refine hp p hm q hn (abs_sub_le_iff.mpr ?_)
  obtain ⟨_,_⟩ := abs_sub_le_iff.mp hq
  obtain ⟨_,_⟩ := abs_sub_le_iff.mp (hg p hm)
  constructor <;> linarith

theorem quotient_dimension (ht : transverse K d) : dimension K thin d := by
  intro e he
  obtain ⟨C,hC,hp⟩ := ht.2.2.1
  obtain ⟨u,hu,hd,T,hT⟩ := ht.2.2.2 e he
  let c := Real.logb 2 (C+1)
  have hc : dy c = C+1 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  refine ⟨max 0 (max T (c/e)),?_⟩
  intro t h
  obtain ⟨ht,hh⟩ := max_le_iff.mp h
  obtain ⟨hT',hc'⟩ := max_le_iff.mp hh
  constructor
  · intro P hP hK
    refine (profiled hp ht hP hK).trans ?_
    have h' : C ≤ dy (e*t) := le_trans (by linarith : C ≤ dy c)
      (dy_mono (by rw [mul_comm];exact (div_le_iff₀ he).mp hc'))
    refine (mul_le_mul_of_nonneg_right h' (dy_pos _).le).trans ?_
    rw [dy_scale,add_mul,add_comm]
  obtain ⟨P,hP,hK,hc'⟩ := hT t hT'
  exact ⟨P,hP,hK,(dy_mono (mul_le_mul_of_nonneg_right hd ht)).trans hc'⟩

theorem dimension_unique {P : Finset (ℝ × ℝ) → ℝ → Prop} {s : ℝ}
    (h : dimension K P d) (h' : dimension K P s) : d = s := by
  suffices le : ∀ {x y : ℝ}, dimension K P x → dimension K P y → x ≤ y by
    exact le_antisymm (le h h') (le h' h)
  intro x y hx hy
  by_contra! e
  have hp : 0 < (x-y)/3 := by linarith
  obtain ⟨u,hu⟩ := hx _ hp
  obtain ⟨v,hv⟩ := hy _ hp
  let t := max 1 (max u v)
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨Q,hQ,hK,hl⟩ := (hu t ((le_max_left _ _).trans (le_max_right _ _))).2
  have h₀ := (hv t ((le_max_right _ _).trans (le_max_right _ _))).1 Q hQ hK
  have he := (mul_le_mul_iff_left₀ ht).mp (dy_strict.le_iff_le.mp (hl.trans h₀))
  linarith

end PeakPressure
