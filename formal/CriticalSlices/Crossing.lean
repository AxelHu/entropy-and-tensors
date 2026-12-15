import CriticalSlices.Slim

/-! A positive projected entropy gap forces many sparsely occupied rows. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Stripe
variable {D : SIFS A E} (S : SIFS B E) (V : Space E) (m : ℕ) {n : ℕ}


def Crosses (d b θ : ℝ) (n : ℕ) :=
  (d+θ*(d-b))*((n:ℝ)*S.chi)+(1+θ)*((S.law n).H (key S V m)+Real.log 2)
    < S.reading n + θ*S.proj V n

lemma crossing (hv : S.Stable V) {d δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hd : d-θ*δ/4 < S.dim) (hp : d + δ < S.costV V) :
    ∀ᶠ n in atTop, Crosses S V m d (finrank ℝ V-δ/2) θ n := by
  let b : ℝ := finrank ℝ V - δ/2
  have he : (d+θ*(d-b)+θ*δ/8)*S.chi < S.s + θ*(S.down V hv).s := by
    rw [SIFS.dim,lt_div_iff₀ S.chi_pos] at hd
    rw [S.costV_eq V hv,←sub_lt_iff_lt_add',lt_div_iff₀ S.chi_pos] at hp
    unfold b
    linarith only [hd,mul_lt_mul_of_pos_left hp hθ,mul_pos (mul_pos hθ hδ) S.chi_pos]
  have hh := (S.reading_limit.add ((S.proj_limit V hv).const_mul θ)).eventually_const_lt he
  let c := θ*δ*S.chi/(16*(1+θ))
  have hc : 0 < c := by have := S.chi_pos; unfold c; positivity
  have ec : (1+θ)*(2*c) = θ*δ*S.chi/8 := by unfold c;field_simp;ring
  filter_upwards [hh,cheap (B:=B) (E:=E) m hc,small_fixed (Real.log 2) hc,
    eventually_gt_atTop (0:ℕ)] with n hs hk hl hn
  change (d+θ*(d-b)+θ*δ/8)*S.chi < S.reading n/n + θ*(S.proj V n/n) at hs
  rw [←mul_div_assoc,←add_div,lt_div_iff₀ (Nat.cast_pos.mpr hn)] at hs
  have hx := ((S.law n).H_code (key S V m) (key S V m) (fun _ _ e => e)).trans_lt hk
  have ht := mul_lt_mul_of_pos_left (add_lt_add hx hl) (by positivity : 0 < 1+θ)
  change (d+θ*(d-b))*((n:ℝ)*S.chi)+(1+θ)*((S.law n).H (key S V m)+Real.log 2)
      < S.reading n + θ*S.proj V n
  linarith only [hs,ht,congrArg (fun x => x * (n:ℝ)) ec]

end Stripe
end FixedSlices
