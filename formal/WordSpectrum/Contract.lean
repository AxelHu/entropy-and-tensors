import WordSpectrum.Templates

/-! Contracting one coefficient index strictly separates a nonzero template from zero. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} {ι : Type} [Fintype ι]

def pre (t : ι) (j : Fin d → ι) : Fin (d+1) → ι :=
  Fin.cons (α:=fun _ => ι) t j

def contract (c : Template p (d+1) ι) (u : ι → ZMod p) : Template p d ι :=
  fun j => ∑ t, c (pre t j) * u t

lemma contract_zero (c : Template p (d+1) ι) : contract c 0 = 0 := by
  ext j; simp [contract]

lemma contract_some {c : Template p (d+1) ι} (hc : c ≠ 0) :
    ∃ u, contract c u ≠ 0 := by
  by_contra! h
  apply hc
  funext j
  have he := congrFun (h (Pi.single (j 0) 1)) (fun i => j i.succ)
  have hf : pre (j 0) (fun i => j i.succ) = j := by
    funext i
    cases i using Fin.cases <;> simp [pre]
  simpa [contract,Pi.single_apply,hf] using he

def mask (c : Template p d ι) : ℝ := if c = 0 then 1 else 0

variable [NeZero p]

def average (c : Template p (d+1) ι) : ℝ := 𝔼 u, mask (contract c u)

lemma avg_pos (c : Template p (d+1) ι) : 0 < average c := by
  rw [average,Fintype.expect_eq_sum_div_card]
  apply div_pos _ (by positivity)
  refine Finset.sum_pos' (fun i _ => by simp [mask]; split <;> simp) ⟨0,Finset.mem_univ _,?_⟩
  simp [contract_zero,mask]

lemma avg_cases (c : Template p (d+1) ι) :
    average c = 1 ∧ mask c = 1 ∨ average c < 1 ∧ mask c = 0 := by
  by_cases hc : c = 0
  · left
    have h : ∀ u, contract c u = 0 := by
      intro u; ext j; simp [contract,hc]
    exact ⟨by simp [average,h,mask],by simp [mask,hc]⟩
  right
  refine ⟨?_,by simp [mask,hc]⟩
  obtain ⟨u,hu⟩ := contract_some hc
  rw [average,Fintype.expect_eq_sum_div_card,div_lt_iff₀ (by positivity),one_mul]
  calc
    _ < ∑ _u : ι → ZMod p, (1:ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _; unfold mask; split <;> simp
      · exact ⟨u,Finset.mem_univ _,by simp [mask,hu]⟩
    _ = _ := by simp

end WordSpectrum
