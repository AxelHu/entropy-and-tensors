import SimilarityDimension.Shell
import SimilarityDimension.MeterWindow

/-! Summable dispersion of exact similarity parameters over arbitrarily late scales. Only one block is ever exchanged. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

variable {c C δ ε t : ℝ} {M b : ℕ}

omit [FiniteDimensional ℝ E] in
lemma late_enough (T : ℝ) (hd : 0 < δ) (C : ℝ) :
    ∃ J : ℕ, ∀ t : ℝ, t ≤ 3*T → ∀ j : ℕ, J ≤ j → 0 < j-t ∧ exp (t-j)*C ≤ δ := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (3*T) (3*T-log (δ/(|C|+1))))
  rw [max_lt_iff] at hJ
  refine ⟨J,fun t ht j hj => ?_⟩
  have hj' : (J:ℝ) ≤ j := by exact_mod_cast hj
  have he := exp_le_exp.mpr (show t-j ≤ log (δ/(|C|+1)) by linarith)
  rw [exp_log (by positivity),le_div_iff₀ (by positivity)] at he
  exact ⟨by linarith,(mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (exp_pos _).le).trans he⟩

theorem late_dispersion (h : D.Strict) (b : ℕ) (hc : 0 < c) (C : ℝ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ n : ℕ, 0 < n → ∀ S : Finset ℕ, (∀ j ∈ S, J ≤ j) →
      (∑ j ∈ S, D.V n b hc C j) ≤ n*ε := by
  let a := ((b:ℝ)+2)*D.high+1
  have ha : 0 < a := by unfold a; have := D.high_pos; positivity
  let e := min (1/4) (D.floorMass b * ε/(4*a))
  have hp : 0 < e := by unfold e; have := D.floor_pos b; positivity
  obtain ⟨δ,T₀,hd,hT⟩ := D.no_involution h hc (D.outer b C) hp
  let T := max T₀ 1
  obtain ⟨J,hJ⟩ := late_enough T hd C
  refine ⟨J,fun n hn S hS => ?_⟩
  obtain ⟨M,hM⟩ := D.long_enough ((↑(S.sup id):ℝ)+D.gap n b)
  obtain ⟨t,ht,hu,hh⟩ := hT T (le_max_left _ _) M
  have hv (j) (hj : j ∈ S) : D.space M n b (j-t) ∧ exp (t-j)*C ≤ δ := by
    obtain ⟨hl,hg⟩ := hJ t hu j (hS j hj)
    have hk : (j:ℝ) ≤ S.sup id := Nat.cast_le.mpr (le_sup (f:=id) hj)
    have ht' : 1 ≤ T := le_max_right _ _
    exact ⟨⟨hl,by linarith⟩,hg⟩
  have hm : 4*a*e ≤ D.floorMass b * ε :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  apply le_of_mul_le_mul_left _ (D.floor_pos b)
  refine (D.shell hc (min_le_left _ _) hh n S hv).trans ?_
  refine (mul_le_mul_of_nonneg_right (D.step_le' n b hn)
    (mul_nonneg (by norm_num) hp.le)).trans ?_
  change n*a*(4*e) ≤ _
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) n)]

theorem dispersion (h : D.Strict) (b : ℕ) (hc : 0 < c) (C : ℝ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ n : ℕ, 0 < n → ∀ S : Finset ℕ,
      (∑ j ∈ S, D.V n b hc C j) ≤ J + n*ε := by
  obtain ⟨J,hJ⟩ := D.late_dispersion h b hc C he
  refine ⟨J,fun n hn S => ?_⟩
  rw [←sum_filter_add_sum_filter_not S (fun j => j < J)]
  refine add_le_add ?_ (hJ _ hn _ (fun j hj => le_of_not_gt (mem_filter.mp hj).2))
  have hs : S.filter (· < J) ⊆ range J := fun j hj => mem_range.mpr (mem_filter.mp hj).2
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => D.V_nn _ _ _ _ _)).trans ?_
  simpa using sum_le_sum (s:=range J) (fun j _ => D.V_le n b hc C j)

end SIFS

end SimilarityDimension
