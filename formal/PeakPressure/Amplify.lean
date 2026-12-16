import PeakPressure.Rates

/-! Amplify a single separated set, with no losses depending on the repetition count. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable {K : Set (ℝ × ℝ)} {t u A : ℝ}

theorem amplify {W : Finset (ℝ × ℝ)} (hK : K.Nonempty) (hA : 0 < A)
    (hw : dy (u*A) ≤ (W.card:ℝ)) (ht : 0 ≤ t) (hu : t < u)
    (hm : ∀ v : ℝ, 0 ≤ v → ∀ P, sample K P v →
      ∃ Q, sample K Q (v+A) ∧ Q.card = W.card*P.card) :
    ample K t := by
  have grow (m : ℕ) : ∃ P, sample K P (m*A) ∧ dy (u*(m*A)) ≤ (P.card:ℝ) := by
    induction m with
    | zero =>
      obtain ⟨P,hP,hc⟩ := singleton_sample hK 0
      exact ⟨P,by simpa using hP,by simp [hc]⟩
    | succ m ih =>
      obtain ⟨P,hP,hp⟩ := ih
      obtain ⟨Q,hQ,hq⟩ := hm _ (by positivity : (0:ℝ) ≤ m*A) _ hP
      rw [Nat.cast_succ,add_mul,one_mul]
      refine ⟨Q,hQ,?_⟩
      rw [mul_add,dy_add,hq,Nat.cast_mul,mul_comm (W.card:ℝ)]
      exact mul_le_mul hp hw (dy_pos _).le (Nat.cast_nonneg _)
  have h₀ := ht.trans hu.le
  refine ⟨u*A/(u-t),?_⟩
  intro e he
  have he' := (div_le_iff₀ (sub_pos.mpr hu)).mp he
  have he₀ := (div_nonneg (mul_nonneg h₀ hA.le) (sub_nonneg.mpr hu.le)).trans he
  let m := ⌊e/A⌋₊
  have hl : (m:ℝ)*A ≤ e := (le_div_iff₀ hA).mp (Nat.floor_le (by positivity))
  have hh : e < ((m:ℝ)+1)*A := (div_lt_iff₀ hA).mp (Nat.lt_floor_add_one _)
  obtain ⟨P,hP,hp⟩ := grow m
  refine ⟨P,?_,hP.2,(dy_mono ?_).trans hp⟩
  · intro p h q h' hq
    exact hP.1 p h q h' (hq.trans (dy_mono (neg_le_neg hl)))
  linarith [mul_le_mul_of_nonneg_left hh.le h₀]

theorem sample_approx (hK : K.Nonempty)
    (h : ∀ w ∈ rates K A, ∀ t : ℝ, 0 ≤ t → t < w → ample K t)
    (e : ℝ) (he : 0 < e) :
    ∃ u : ℝ, 0 ≤ u ∧ projDim K A-e ≤ u ∧ ample K u := by
  rcases le_total (projDim K A) e with hl|hl
  · refine ⟨0,le_rfl,sub_nonpos.mpr hl,0,?_⟩
    intro t _
    obtain ⟨P,hp,hc⟩ := singleton_sample hK t
    exact ⟨P,hp.1,hp.2,by simp [hc]⟩
  have hne : (rates K A).Nonempty := ⟨0,zero_rate hK A⟩
  obtain ⟨w,hw,he'⟩ := exists_lt_of_lt_csSup hne
    (show projDim K A-e < sSup (rates K A) from sub_lt_self _ he)
  exact ⟨_,sub_nonneg.mpr hl,le_rfl,h w hw _ (sub_nonneg.mpr hl) he'⟩

end PeakPressure
