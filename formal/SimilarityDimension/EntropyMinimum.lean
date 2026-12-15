import SimilarityDimension.MaximalQuotient

/-! The invariant minimum follows from entropy equality for strict quotients. It is already unconditional for sublinear rotation entropy. -/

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

open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

open Filter Topology

def Scores := {d : ℝ | ∃ (W : Submodule ℝ E) (hw : D.Stable W),
  d = finrank ℝ W + (D.down W hw).rate / D.chi}

lemma down_score :
    D.dim ≤ finrank ℝ V + (D.down V h).rate / D.chi := by
  rw [dim,div_le_iff₀ D.chi_pos,add_mul,div_mul_cancel₀ _ D.chi_pos.ne']
  linarith [(D.down V h).s_exact,D.down_tariff V h]

lemma attains (hv : D.Saturated V) (he : (D.down V h).s = (D.down V h).rate) :
    D.dim = finrank ℝ V + (D.down V h).rate / D.chi := by
  rw [dim,div_eq_iff D.chi_pos.ne',add_mul,div_mul_cancel₀ _ D.chi_pos.ne',
    D.down_tight V h hv,he,add_comm]

theorem minimum (hf : D.Full)
    (he : ∀ (W : Submodule ℝ E) (hw : D.Stable W), (D.down W hw).Full →
      (D.down W hw).Strict → (D.down W hw).s = (D.down W hw).rate) :
    IsLeast D.Scores D.dim := by
  obtain ⟨W,hs,hm,hw⟩ := D.largest
  refine ⟨⟨W,hw,D.attains W hw hs (he W hw (D.down_full W hw hf)
    (D.down_strict W hw hs hm))⟩,?_⟩
  rintro _ ⟨Y,hy,rfl⟩
  exact D.down_score _ _

def Slow : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (D.law n).H D.O ≤ ε*n

lemma down_slow (hs : D.Slow) : (D.down V h).Slow := by
  intro ε he
  filter_upwards [hs _ he] with n hn
  refine ((D.law n).H_mono (D.down V h).O D.O ?_).trans hn
  intro x y e
  ext z
  have hx := D.down_O V h x z
  have hy := D.down_O V h y z
  rw [out_val,e] at hx
  rw [out_val] at hy
  exact congrArg Subtype.val (hx.trans hy.symm)

theorem slow_minimum (hf : D.Full) (hs : D.Slow) :
    IsLeast D.Scores D.dim :=
  D.minimum hf fun W hw hf he =>
    (D.down W hw).strict_slow he hf (D.down_slow W hw hs)


end SIFS

end SimilarityDimension
