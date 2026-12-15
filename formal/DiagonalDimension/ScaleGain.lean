import DiagonalDimension.NoiseBudget

/-! Average the simultaneous perturbation test over an arbitrary coupled source and scale. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (s X : Ω → I → ℝ) (ν : Law Γ) (Z : Γ → I → ℝ)

/-- The reciprocal scales and all coordinates are revealed in parallel.
Sign changes of the scales are allowed. -/
def signal := CE μ s (fun x => grid (s x) (X x))

def shifted := signal (indep μ ν) (fun t => s t.1) (join X Z)

def gain := shifted μ s X ν Z - signal μ s X

def atScale (r : I → ℝ) (Z : Γ → I → ℝ) (z : Γ) := Z z / r

omit [Fintype I] in
lemma signal_eq : signal μ s X = mean μ (fun x => gridH (post μ s x) (X/s)) :=
  CE_eq _ _ _

omit [Fintype I] in
lemma shifted_eq : shifted μ s X ν Z =
    mean μ (fun x => gridH (indep (post μ s x) ν) (join (X/s) (atScale (s x) Z))) := by
  rw [shifted,signal,CE_left]
  refine mean_eq μ fun x hx => ?_
  have h (p : Ω × Γ) (hp : 0 < (indep (post μ s x) ν).p p) :
      grid (s p.1) (join X Z p) = tags (join (X/s) (atScale (s x) Z)) p := by
    have hs := ((post_pos μ s hx).mp ((maps_fst _ ν).positive hp)).2
    simp only [grid,tags,join,Pi.div_apply,atScale]
    congr 1
    funext i
    simp only [Pi.div_apply,Pi.add_apply,add_div]
    rw [hs]
  exact H_equiv _ fun p q hp hq => by rw [h p hp,h q hq]

omit [Fintype I] in
lemma gain_eq : gain μ s X ν Z =
    mean μ (fun x => gridGain (post μ s x) ν (X/s) (atScale (s x) Z)) := by
  rw [gain,shifted_eq,signal_eq,←mean_sub]
  rfl

lemma shifted_ge : signal μ s X ≤ shifted μ s X ν Z + fee I 2 := by
  rw [signal_eq,shifted_eq]
  exact (mean_mono μ fun x => old_box (post μ s x) (X/s) ν (atScale (s x) Z)).trans_eq
    (by rw [mean_add,mean_const];rfl)

lemma gain_ge : -fee I 2 ≤ gain μ s X ν Z := by
  unfold gain
  linarith [shifted_ge μ s X ν Z]

variable {A : Type*} [Fintype A] [DecidableEq A] (ρ : A → Law Γ) (Y : A → Γ → I → ℝ)

lemma gain_family (B : Finset A) :
    gain μ s X (joint ρ) (tally Y B) ≤ fee I (B.card+1) +
      ∑ a ∈ B, (gain μ s X (ρ a) (Y a) + fee I 2) := by
  have he r : atScale r (tally Y B) = tally (fun a => atScale r (Y a)) B := by
    funext z i
    simp only [tally,atScale,Pi.div_apply,sum_apply,div_eq_mul_inv,sum_mul,Pi.mul_apply,Pi.inv_apply]
  rw [gain_eq]
  simp_rw [he]
  have h := mean_mono μ fun x =>
    gains_add (post μ s x) ρ (X/s) (fun a => atScale (s x) (Y a)) B
  simp only [mean_add,mean_const,mean_sum] at h
  simp_rw [fun a => gain_eq μ s X (ρ a) (Y a)]
  exact h

end DiagonalDimension
