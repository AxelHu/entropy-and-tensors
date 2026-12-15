import DiagonalDimension.Typical

/-! Uniform error on an arbitrary coordinate schedule, summable along the squares. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

def lost {Ω : Type*} [Fintype Ω] (μ : Law Ω) (U : Finset Ω) : ℝ := μ.mass Uᶜ

lemma lost_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : Law Ω) (U : Finset Ω) :
    lost μ U = μ.mass Uᶜ := by
  unfold lost
  congr 1
  ext x
  simp

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

theorem exceptional (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ (S T : Mask I (n*M)) (b : ℝ), (n:ℝ) ≤ b →
    lost (D.law (n*M)) (D.typical S T b) ≤ C / n := by
  let f (p : Finset I × Finset I × Meter I) := power D.μ (D.reading p.1 p.2.1 p.2.2)
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  let R := |C|+1
  have hR : 0 < R := by unfold R; positivity
  let C' := (Fintype.card (Meter I):ℝ) * (M*R)
  have hc : 0 ≤ C' := by unfold C'; positivity
  refine ⟨C'+1,by positivity,fun n hn S T b hb => ?_⟩
  let g (i : Meter I) (j : Fin (n*M)) := D.reading (S j) (T j) i
  have hp (i j) : power D.μ (g i j) ≤ R := by
    refine (show f (S j,T j,i) ≤ C from hC (Set.mem_range_self _)).trans ?_
    unfold R
    linarith [le_abs_self C]
  have he := fluctuations D.μ g hp n (Nat.cast_nonneg _)
  have hsub := m_mono (D.law (n*M)) (E:=(D.typical S T b)ᶜ)
    (F:=univ.filter fun w => ∃ i, (n:ℝ) < |dev D.μ (g i) w|) (by
      intro x hx
      simp only [typical,mem_compl,mem_filter,mem_univ,true_and] at hx
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      exact mem_filter.mpr ⟨mem_univ _,i,hb.trans_lt hi⟩)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [lost_eq, le_div_iff₀ hn']
  refine le_trans ?_ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  rw [←mul_le_mul_iff_left₀ hn',mul_assoc,←sq]
  refine ((mul_le_mul_of_nonneg_right hsub (sq_nonneg _)).trans he).trans_eq ?_
  rw [Nat.cast_mul]
  unfold C'
  ring

end DIFS

end DiagonalDimension
