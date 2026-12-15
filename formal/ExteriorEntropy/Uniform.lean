import ExteriorEntropy.Scaling

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {D Q B : ℕ} {L : ℝ}

lemma ambient_budget [FiniteDimensional K V] [Finite K]
    (hs : uniform s r) (hne : s.Nonempty) (hr : k+2 ≤ r) (hL : L ≤ 1)
    (hp : raw s r (k+2) L ≤ (k+2:ℝ)*amount s r L)
    (ha : r ≤ B) (hb : amount s r L ≤ (B:ℝ)^2)
    (hn : n ≤ B^2) (hQ : (k+6)*B^(k+5) ≤ 2^Q) :
    (1 + pressure s r (k+2))*r+n+2 ≤ Nat.card K^Q := by
  have hC : (0:ℝ) < r.choose (k+2) := by exact_mod_cast Nat.choose_pos hr
  have hw : (r:ℝ) ≤ width s := by exact_mod_cast width_at_least hs hne
  have h1 := hp.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [raw_eq hs hr] at h1
  have h2 := le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hL)
    (sub_nonneg.mpr hw))) h1
  rw [div_le_iff₀ hC,mul_comm _ (r.choose (k+2):ℝ)] at h2
  have hz : pressure s r (k+2) ≤ r.choose (k+2)*((k+2)*B^2) := by exact_mod_cast h2
  exact (poly_holds (by omega) ha hn hz).trans
    (hQ.trans (Nat.pow_le_pow_left (two_field K) Q))

/-- The two-branch bound with a uniform elementary loss factor.
Both the field and the full ambient vector space are quantified *after*
the threshold; neither must stay fixed as r grows. -/
theorem uniform_cost (k D : ℕ) (hD : 2 ≤ D) :
    ∃ R : ℕ, ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] [Finite K] {s : Finset (Submodule K V)}
      {r : ℕ} {L : ℝ},
      uniform s r → s.Nonempty → R ≤ r → 0 ≤ L → L ≤ 1 →
      target (k+2) D r L (amount s r L) ≤ raw s r (k+2) L := by
  let A := scale k D
  let B := narrow k D
  obtain ⟨t,ht⟩ := poly_reserve k (2*A*B)
  let T₀ := t + 2*D+16
  refine ⟨start (k+2) D + 2*D*(k+1) + A + A*B*T₀,?_⟩
  intro K V _ _ _ _ _ s r L hs hne hr hL hL'
  have hdeg := start_degree (k+2) D
  have hk : k+2 ≤ r := by omega
  have hr0 : 0 < r := by omega
  have hy := amount_pos hs hne hr0 hL'
  by_cases hp : raw s r (k+2) L ≤ (k+2:ℝ)*amount s r L
  · rcases le_or_gt (B*(amount s r L/r^2)) 1 with h|h
    · exact small_target hD hL' hy (raw_pos hs hne hk hL') hr0 (by omega) h
        (combined_linear hs hne hk hL hL')
    have hT : 1 ≤ T₀ := by unfold T₀;omega
    obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := allocate (A := A) (B := B) (r := r) (y := amount s r L)
      (scale_pos k hD) (narrow_pos hD k)
      hT (by omega) h
    obtain ⟨n,hn,h₄,h₅⟩ := rounded hD hy h₃
    have hq : 2*D+16 ≤ Q := by unfold T₀ at hQ;omega
    have he := ht Q (by unfold T₀ at hQ;omega)
    have hw := ambient_budget hs hne hk hL' hp h₂ h₃ h₅ he
    have hn' := size_with_pad hs hne hD hq (by change A ≤ r;omega) hk hL' h₁ hp h₄
    exact (target_score hD hL' hy (k+1) r hn).trans
      (effective_score hs hD (by omega) hL hL' hw hn')
  exact (target_trivial hD hL hL' hy hr0 k).trans (not_le.mp hp).le

end ExteriorEntropy
end
