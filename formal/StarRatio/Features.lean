import StarRatio.Moments
import StarRatio.Radial

/-! Remove the uniform angular mode, independently in every tensor degree. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι]

def features (n : ℕ) (α : Fin n → Fin (finrank ℝ E)) (x : Shell E) :=
  ∏ i, ⟪(x:E),stdOrthonormalBasis ℝ E (α i)⟫

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma features_cont (n : ℕ) (α : Fin n → Fin (finrank ℝ E)) : Continuous (features (E:=E) n α) :=
  continuous_finset_prod _ fun _ _ => continuous_subtype_val.inner continuous_const

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma features_inner (n : ℕ) (x y : Shell E) :
    (∑ α, features n α x * features n α y) = ⟪(x:E),(y:E)⟫^n := by
  let b := stdOrthonormalBasis ℝ E
  have he := Fintype.prod_sum (fun (_ : Fin n) (j : Fin (finrank ℝ E)) =>
    ⟪(x:E),b j⟫ * ⟪(y:E),b j⟫)
  have hb := b.sum_inner_mul_inner (x:E) (y:E)
  simp_rw [real_inner_comm (y:E)] at hb
  simp only [hb,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] at he
  exact he.symm.trans (congrArg (· ^ n) (real_inner_comm (x:E) (y:E)))

def bar (n : ℕ) (α : Fin n → Fin (finrank ℝ E)) :=
  ∫ x, features n α x ∂uniform E

lemma features_bar (n : ℕ) (x : Shell E) :
    ∑ α, features n α x * bar (E:=E) n α = mom E n := by
  simp only [bar,←integral_const_mul]
  rw [← integral_finset_sum _ (fun α _ =>
    (avg_int (features_cont n α)).const_mul (features n α x))]
  simp_rw [features_inner,mom_eq]

variable (E) in
lemma bar_self (n : ℕ) : ∑ α, bar (E:=E) n α * bar (E:=E) n α = mom E n := by
  have h := integral_congr_ae (μ:=uniform E) (Eventually.of_forall
    (fun x : Shell E => features_bar n x))
  rw [integral_finset_sum _ (fun α _ =>
    (avg_int (features_cont n α)).mul_const _),integral_const] at h
  simp only [integral_mul_const,probReal_univ,one_smul] at h
  exact h

lemma centered (x : ι → Shell E) (n : ℕ) :
    Positive (fun i j => ⟪(x i:E),(x j:E)⟫^n - mom E n) := by
  let a := fun α i => features n α (x i)-bar (E:=E) n α
  have he (i j) : ⟪(x i:E),(x j:E)⟫^n - mom E n = ∑ α, a α i*a α j := by
    have h (α) : a α i*a α j =
        features n α (x i)*features n α (x j) -
        features n α (x i)*bar (E:=E) n α -
        features n α (x j)*bar (E:=E) n α +
        bar (E:=E) n α*bar (E:=E) n α := by unfold a;ring
    simp only [h,sum_add_distrib,sum_sub_distrib,features_inner,features_bar,bar_self]
    ring
  intro v
  simp only [he,mul_sum]
  rw [show (∑ i, ∑ j, ∑ α, v i*v j*(a α i*a α j)) =
      ∑ α, ∑ i, ∑ j, v i*v j*(a α i*a α j) from by
        rw [sum_comm (f:=fun α i => ∑ j, v i*v j*(a α i*a α j))]
        exact sum_congr rfl fun i _ => sum_comm]
  exact sum_nonneg fun α _ => (Schur.gram (a α)).positive v

end StarRatio
