import PeakPressure.Ordered

/-! Dimension as explicit two-sided packing estimates at all sufficiently fine real scales. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def dimension (K : Set (ℝ × ℝ)) (P : Finset (ℝ × ℝ) → ℝ → Prop) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    (∀ Q : Finset (ℝ × ℝ), P Q t → (∀ p ∈ Q, p ∈ K) → (Q.card:ℝ) ≤ dy ((s+ε)*t)) ∧
    ∃ Q : Finset (ℝ × ℝ), P Q t ∧ (∀ p ∈ Q, p ∈ K) ∧ dy ((s-ε)*t) ≤ (Q.card:ℝ)

variable {K : Set (ℝ × ℝ)} {s e r : ℝ}

theorem real_upper (hu : upper K s) (he : 0 < e) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ∀ Q : Finset (ℝ × ℝ), separated Q t → (∀ p ∈ Q, p ∈ K) →
    (Q.card:ℝ) ≤ dy ((s+e)*t) := by
  obtain ⟨N,hN⟩ := hu (s+e/2) (by linarith)
  let a := max 0 (s+e/2)
  refine ⟨max N (a/(e/2)),?_⟩
  intro t ht Q hQ hq
  have h₁ := (le_max_left _ _).trans ht
  have h₂ := (div_le_iff₀ (half_pos he)).mp ((le_max_right _ _).trans ht)
  let n := ⌈t⌉₊
  have ht' : t ≤ n := Nat.le_ceil _
  have hn : (n:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one (by exact (Nat.cast_nonneg N).trans h₁)).le
  have hsep : separated Q n := fun p hp q hj hx hy => hQ p hp q hj
    (hx.trans (dy_mono (neg_le_neg ht'))) (hy.trans (dy_mono (neg_le_neg ht')))
  refine (hN n (Nat.cast_le.mp (h₁.trans ht')) Q hsep hq).trans (dy_mono ?_)
  have hs : (s+e/2)*(n-t) ≤ a :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr ht')).trans
      (le_trans (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)-t ≤ 1)
        (by exact le_max_left _ _ : 0 ≤ a)) (by rw [mul_one]))
  linarith

theorem real_lower (hK : K.Nonempty) (hl : lower K s) (he : 0 < e) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → packed K t ((s-e)*t) := by
  by_cases hh : s ≤ e
  · obtain ⟨p,hp⟩ := hK
    refine ⟨0,fun t ht => ⟨{p},by simp [separated],by simpa using hp,?_⟩⟩
    simpa using dy_mono (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) ht)
  let a := s-e/2
  have ha : 0 ≤ a := by unfold a; linarith
  obtain ⟨N,hN⟩ := hl a ha (by unfold a;linarith)
  refine ⟨max N (a/(e/2)),?_⟩
  intro t ht
  have h₁ := (le_max_left _ _).trans ht
  have h₂ := (div_le_iff₀ (half_pos he)).mp ((le_max_right _ _).trans ht)
  let n := ⌊t⌋₊
  have hn : (n:ℝ) ≤ t := Nat.floor_le ((Nat.cast_nonneg N).trans h₁)
  have ht' : t < n+1 := Nat.lt_floor_add_one _
  obtain ⟨Q,hQ,hq,h⟩ := hN n (Nat.le_floor h₁)
  refine ⟨Q,fun p hp q hj hx hy => hQ p hp q hj
    (hx.trans (dy_mono (neg_le_neg hn))) (hy.trans (dy_mono (neg_le_neg hn))),
    hq,(dy_mono ?_).trans h⟩
  have h₃ := mul_le_mul_of_nonneg_left ht'.le ha
  unfold a at *
  linarith

theorem real_dimension (hK : K.Nonempty) (hu : upper K s) (hl : lower K s) :
    dimension K separated s := by
  intro e he
  obtain ⟨u,hu'⟩ := real_upper hu he
  obtain ⟨v,hv'⟩ := real_lower hK hl he
  exact ⟨max u v,fun t ht => ⟨hu' t ((le_max_left _ _).trans ht),
    hv' t ((le_max_right _ _).trans ht)⟩⟩

end PeakPressure
