import PeakPressure.Stack

/-! The transverse dimension as the supremum of finite packing rates; no separation on the line. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable {K : Set (ℝ × ℝ)} {C d e R t u : ℝ}

def rates (K : Set (ℝ × ℝ)) (C : ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ ∃ e : ℝ, 0 ≤ e ∧ ∃ W, sample K W e ∧ dy (x*(e+C)) ≤ (W.card:ℝ)}

def projDim (K : Set (ℝ × ℝ)) (C : ℝ) := sSup (rates K C)

theorem singleton_sample (hK : K.Nonempty) (t : ℝ) :
    ∃ P : Finset (ℝ × ℝ), sample K P t ∧ (P.card:ℝ) = 1 := by
  obtain ⟨p,hp⟩ := hK
  exact ⟨{p}, ⟨by simp [thin],by simpa using hp⟩,by simp⟩

theorem zero_rate (hK : K.Nonempty) (C : ℝ) : 0 ∈ rates K C := by
  obtain ⟨P,hP,hc⟩ := singleton_sample hK 0
  exact ⟨le_rfl,0,le_rfl,P,hP,by simp [hc]⟩

theorem rate_ub (hc : 0 < C) (hr : 0 ≤ R) (he : R+1 ≤ dy C)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R) : (1:ℝ) ∈ upperBounds (rates K C) := by
  rintro x ⟨_,t,ht,P,hp,hp'⟩
  have hh : 1 ≤ dy t := by simpa using dy_mono ht
  refine (mul_le_mul_iff_left₀ (add_pos_of_nonneg_of_pos ht hc)).mp
    (dy_strict.le_iff_le.mp ?_)
  rw [one_mul,dy_add]
  refine (hp'.trans (size_sample hp hr hR)).trans ?_
  exact le_trans (by linarith : dy t * R + 1 ≤ dy t * (R+1))
    (mul_le_mul_of_nonneg_left he (dy_pos t).le)

theorem rate_profile (hc : 0 < C) (hr : 0 ≤ R) (he : R+1 ≤ dy C)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R) (hK : K.Nonempty) :
    0 ≤ projDim K C ∧ projDim K C ≤ 1 ∧
    ∃ M : ℝ, 0 ≤ M ∧ profile K (projDim K C) M := by
  have hu := rate_ub hc hr he hR
  have hd : 0 ≤ projDim K C := le_csSup ⟨1,hu⟩ (zero_rate hK C)
  let a := projDim K C
  refine ⟨hd,csSup_le ⟨0,zero_rate hK C⟩ hu,
    dy (a*C) * dy a, (mul_pos (dy_pos _) (dy_pos _)).le,make_profile hr hR ?_⟩
  intro e he' P hP
  change (P.card:ℝ) ≤ dy (a*C) * dy (a*e)
  rw [dy_scale,← mul_add,add_comm C]
  by_contra! h
  obtain ⟨y,h₁,h₂⟩ := realize_log h
  have hp : 0 < e+C := add_pos_of_nonneg_of_pos he' hc
  have hl : a < y/(e+C) := (lt_div_iff₀ hp).mpr h₂
  have hx : y/(e+C) ∈ rates K C :=
    ⟨hd.trans hl.le,e,he',P,hP,by rw [div_mul_cancel₀ _ hp.ne'];exact h₁⟩
  exact hl.not_ge (le_csSup ⟨1,hu⟩ hx)

theorem improve_profile (h : profile K d C) (hC : 0 ≤ C) (ht : d ≤ t) :
    profile K t C := by
  intro e he
  obtain ⟨P,hp,hP⟩ := h e he
  exact ⟨P,hp.trans (mul_le_mul_of_nonneg_left
    (dy_mono (mul_le_mul_of_nonneg_right ht he)) hC),hP⟩

end PeakPressure
