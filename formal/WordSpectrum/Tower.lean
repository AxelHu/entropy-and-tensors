import WordSpectrum.Reduction
import WordSpectrum.Products
import WordSpectrum.Amplify
import WordSpectrum.Initial

/-! Every nonzero template, or finite list, has full derivative depth under Kronecker products. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p : ℕ} [NeZero p] {ι S U : Type} [Fintype ι] [Fintype S] [Fintype U]

def distribute (w : S → ℝ) (v : S × U) := w v.1 / (Fintype.card U:ℝ)

lemma weighted (w : S → ℝ) (f : S → U → ℝ) :
    score (distribute w) (fun v : S × U => f v.1 v.2) = score w (fun i => 𝔼 u, f i u) := by
  simp only [score,distribute,Fintype.sum_prod_type,Fintype.expect_eq_sum_div_card,
    Finset.mul_sum,div_mul_eq_mul_div,← mul_div_assoc,Finset.sum_div]

theorem dense_arrays (d : ℕ) {S : Type} [Fintype S]
    (c : S → Template p (d+1) ι) (hc : ∃ i, c i ≠ 0) :
    Deep (readings c) (fun i => mask (c i)) (depth d) := by
  induction d generalizing S with
  | zero =>
    apply deep_zero
    simpa only [probe_single] using realize c (single_multi (p:=p))
  | succ d ih =>
    obtain ⟨i,hi⟩ := hc
    have hp : ∀ j, 0 < average (c j) := fun _ => avg_pos _
    refine amplify readings_mul (readings_pos (by omega)) (readings_one c)
      ?_ hp (fun _ => avg_cases _) ⟨i,by simp [mask,hi]⟩
    let t : S × (ι → ZMod p) → Template p (d+1) ι :=
      fun v => contract (c v.1) v.2
    obtain ⟨u,hu⟩ := contract_some hi
    intro w hw
    have hw' : ∀ v : S × (ι → ZMod p), 0 < distribute w v :=
      fun _ => div_pos (hw _) (by positivity)
    have h := ih t ⟨(i,u),hu⟩ _ hw'
    have he : reads (readings t) (distribute w) ⊆ reads (readings c) w := by
      apply closure_mono
      rintro _ ⟨b,⟨X,f,hf,rfl⟩,rfl⟩
      refine ⟨_,realize c (extra_multi hf),?_⟩
      simp only [probe_extra (Nat.succ_pos _) _ hf]
      exact (weighted w (fun j v => probe (contract (c j) v) f)).symm
    change score w (fun j => 𝔼 v, mask (contract (c j) v)) ∈ _
    rw [← weighted]
    exact stage_mono he _ h

end WordSpectrum
