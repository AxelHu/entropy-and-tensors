import Pruning.Tests

/-! A positively weighted outcome realizes the ratio against the squared total mass. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

theorem select {A : Type} {L : Mix A} {P : A → Prop} (h : L.all P)
    (f g z : A → ℝ) (hz : 0 < L.avg z)
    (hn : ∀ x, P x → 0 ≤ z x)
    (he : ∀ x, P x → z x = 0 → f x = g x) (hs : L.avg f ≤ L.avg g) :
    ∃ x, P x ∧ 0 < z x ∧ f x ≤ g x := by
  obtain ⟨I,iI,p,v,hp,_,hv,ha⟩ := Mix.flatten h
  rw [ha] at hz
  rw [ha,ha] at hs
  have hi : ∃ i, 0 < p i * z (v i) := by
    by_contra! hb
    exact hz.not_ge (sum_nonpos fun i _ => hb i)
  obtain ⟨i,hi⟩ := hi
  have h1 : 0 < p i := lt_of_le_of_ne (hp i) fun h0 => by simp [←h0] at hi
  have h2 : 0 < z (v i) := (mul_pos_iff_of_pos_left h1).mp hi
  by_contra! hx
  refine hs.not_gt (sum_lt_sum ?_
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hx _ (hv i) h2) h1⟩)
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j)
  rcases (hn _ (hv j)).eq_or_lt with heq|hp'
  · exact (he _ (hv j) heq.symm).ge
  · exact (hx _ (hv j) hp').le

variable {X S : Type} [Fintype X] [Fintype S]

theorem select_energy {μ : X → ℝ} {a : ℝ} {L : Mix (X → ℝ)}
    (h : Kernel a μ L) (hp : ∀ x, 0 ≤ μ x) (hu : mass μ univ = 1)
    {P : (X → ℝ) → Prop} (hP : L.all P) {w : X → S → ℝ}
    (hw : ∀ x i, 0 ≤ w x i) (U : X → S → Finset X) :
    ∃ ν, Good μ ν ∧ P ν ∧ 0 < mass ν univ ∧
      a * energy w U ν ≤ cost w U μ a * (mass ν univ)^2 := by
  have hz := h.expect univ
  rw [hu] at hz
  have hq := energy_avg h hu hw U
  have hr := (le_mul_of_one_le_right (cost_nonneg hp a hw U) (second_total h hu))
  have hs := hq.trans hr
  rw [←Mix.left,←Mix.left] at hs
  obtain ⟨ν,hh,hv,e⟩ := select (Mix.join h.good hP) _ _ (fun ξ => mass ξ univ)
    (by rw [hz]; exact zero_lt_one)
    (fun _ t => mass_pos (fun x => (t.1 x).1) _)
    (fun ν t ht => by dsimp at ht;rw [energy_zero (fun x => (t.1 x).1) ht,ht];ring)
    hs
  exact ⟨ν,hh.1,hh.2,hv,e⟩

end Pruning
