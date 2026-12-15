import ExtremeBalls.Frame

/-! A centre can be moved strictly inside finitely many balls if all tight labels admit a common improving direction. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma better {p x y : E} (h : dist p y ^ 2 < dist p x ^ 2) :
    0 < ⟪p-x,y-x⟫ := by
  have he : dist p y ^ 2 = ‖(p-x)-(y-x)‖ ^ 2 := by rw [sub_sub_sub_cancel_right,dist_eq_norm]
  rw [he,norm_sub_sq_real,dist_eq_norm] at h
  nlinarith [sq_nonneg ‖y-x‖]

def Ready (x u : E) (r : ℝ) (p : E) :=
  dist p x ^ 2 < r ∨ (dist p x ^ 2 = r ∧ 0 < ⟪p-x,u⟫)

lemma Ready.walk {p x u : E} {r : ℝ} (h : Ready x u r p) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, dist p (x+e • u) ^ 2 < r := by
  rcases h with h|⟨h,hu⟩
  · have ht : ContinuousAt (fun e : ℝ => dist p (x+e • u) ^ 2) 0 := by fun_prop
    exact (ht.tendsto.eventually (eventually_lt_nhds (b:=r) (by simpa))).filter_mono
      nhdsWithin_le_nhds
  have ht : ContinuousAt (fun e : ℝ => e*‖u‖^2) 0 := by fun_prop
  have hs := ht.tendsto.eventually (eventually_lt_nhds (b:=2*⟪p-x,u⟫) (by simpa using hu))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin]
    with e he hp
  change 0 < e at hp
  rw [← h,dist_eq_norm,dist_eq_norm,← sub_sub,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_of_nonneg hp.le]
  nlinarith [mul_lt_mul_of_pos_left he hp]

lemma walk {W : Type*} [Finite W] {x u : E} {r : ℝ} (f : W → E) (P : W → Prop)
    (h : ∀ i, P i → Ready x u r (f i)) :
    ∃ y : E, ∀ i, P i → dist (f i) y ^ 2 < r := by
  have ht : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, P i → dist (f i) (x+e • u) ^ 2 < r := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    exact fun hi => (h _ hi).walk
  obtain ⟨e,he⟩ := ht.exists
  exact ⟨x+e • u,he⟩

end ExtremeBalls
