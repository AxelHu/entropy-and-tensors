import AffineEmbeddings.Price

/-! The cutoff is never reached: retain only offers with at least two points. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}
variable {L W : ℕ} {ε : ℝ} {I : Finset ℕ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {b C : ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma cap_ceiling [Fintype A] (s : m.State) (hb : 0 < b) (C : ℝ) :
    ∃ l : ℕ, 0 < l ∧ ∀ K : ℕ, 0 < K → m.capacity (4*K) + C < b * (l*K:ℕ) * Real.log 2 := by
  obtain ⟨D,hD,hd⟩ := m.capacity_linear s
  obtain ⟨l,hl⟩ := exists_nat_gt ((4*D+|C|)/(b*Real.log 2))
  have hp := mul_pos hb log_two
  have hl' : (0:ℝ) < l := lt_trans (by positivity) hl
  refine ⟨l,by exact_mod_cast hl',?_⟩
  intro K hK
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hl) (Nat.cast_pos.mpr hK)
  have h₂ := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _)
    (show (1:ℝ) ≤ K by exact_mod_cast hK))
  have h₃ := hd (4*K) (by omega)
  push_cast at h₃ ⊢
  linarith only [h₁,h₂,h₃]

lemma Price.pay (hp : m.Price b C) (hb : 0 < b)
    (h : m.Plan K L R W δ ε) (hL : m.capacity (4*K)+C < b*L*Real.log 2)
    (p : m.Palette δ) (ω : Bits T) (ht : W+t ≤ T) (hP : m.Pool T P)
    (hs : s ∈ P) (hi : Schedule n R t I) :
    Real.log #(basis P ω s t (4*K)) + b * dues p s ω t n K I ≤ m.capacity (4*K) + C := by
  let f := offer p s ω t n K
  let E := I.filter fun i => 2 ≤ #(f i)
  have hei : E ⊆ I := filter_subset _ _
  have hsize : #E ≤ L := by
    by_contra! he
    obtain ⟨J,hj,hc⟩ := exists_subset_card_eq he.le
    have hm := hp h p ω ht hP hs (hi.sub (hj.trans hei)) hc.le
    have hd : L*Real.log 2 ≤ dues p s ω t n K J := by
      calc
        _ = ∑ _ ∈ J, Real.log 2 := by rw [sum_const,hc,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun j h' => Real.log_le_log (by norm_num)
          (by exact_mod_cast (mem_filter.mp (hj h')).2)
    linarith only [mul_le_mul_of_nonneg_left hd hb.le,hm,hL,Real.log_natCast_nonneg #(basis P ω s t (4*K))]
  have heq : dues p s ω t n K E = dues p s ω t n K I := by
    refine sum_subset hei ?_
    intro i hi hi'
    have hu : ¬ 2 ≤ #(f i) := fun hv => hi' (mem_filter.mpr ⟨hi,hv⟩)
    have hh : 0 < #(f i) := card_pos.mpr (noise_ne _ _ _ _ _ _)
    change Real.log #(f i) = 0
    rw [show #(f i) = 1 by omega,Nat.cast_one,Real.log_one]
  rw [← heq]
  exact hp h p ω ht hP hs (hi.sub hei) hsize

end Model
end AffineEmbeddings
