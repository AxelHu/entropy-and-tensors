import DiagonalDimension.EntropyJoin
import DiagonalDimension.ScaleGain

/-! Grid estimates for two independent pieces; the first can be unbounded. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

def mulSc (s : Ω → I → ℝ) (t : Γ → I → ℝ) (p : Ω × Γ) := s p.1 * t p.2

def series (s X : Ω → I → ℝ) (Y : Γ → I → ℝ) (p : Ω × Γ) := X p.1 + s p.1 * Y p.2

variable (μ : Law Ω) (s X : Ω → I → ℝ) (ν : Law Γ) (t Y : Γ → I → ℝ)

def readout (p : Ω × Γ) := series s X Y p / mulSc s t p

omit [Fintype I] [Fintype Ω] [Fintype Γ] in
lemma readout_back (hs : ∀ x i, s x i ≠ 0) (ht : ∀ y i, t y i ≠ 0)
    (p : Ω × Γ) (i : I) :
    X p.1 i / s p.1 i = readout s X t Y p i * t p.2 i - Y p.2 i := by
  simp only [readout,series,mulSc,Pi.div_apply,Pi.add_apply,Pi.mul_apply]
  have := hs p.1 i
  have := ht p.2 i
  field_simp
  ring

omit [Fintype I] [Fintype Ω] [Fintype Γ] in
lemma readout_front (hs : ∀ x i, s x i ≠ 0) (x : Ω) (y : Γ) (i : I) :
    Y y i / t y i = readout s X t Y (x,y) i - (X x i / s x i) / t y i := by
  simp only [readout,series,mulSc,Pi.div_apply,Pi.add_apply,Pi.mul_apply]
  rw [←div_div,←sub_div,add_div,mul_div_cancel_left₀ _ (hs x i)]
  ring

lemma recover_prefix (hs : ∀ x i, s x i ≠ 0) (ht : ∀ y i, t y i ≠ 0)
    (hu : ∀ y i, |t y i| ≤ 1) {M : ℕ} (hy : ∀ y i, |Y y i| ≤ (M:ℝ)) :
    CE (indep μ ν) (finer (fun p => (s p.1,t p.2)) (tags (readout s X t Y)))
      (fun p => grid (s p.1) (X p.1)) ≤ fee I (2*(1+2*M)+1) := by
  refine close_fee (indep μ ν) (finer (fun p => (s p.1,t p.2)) (tags (readout s X t Y)))
    (fun p => X p.1 / s p.1) (n:=1+2*M) ?_
  intro p q _ _ e i
  have h := same_cell (x:=readout s X t Y q i) (y:=readout s X t Y p i)
    (congrFun (Prod.mk.inj e).2 i)
  have h' := mul_le_mul h (hu p.2 i) (abs_nonneg _) zero_le_one
  rw [←abs_mul,one_mul,sub_mul] at h'
  simp only [Pi.div_apply]
  rw [readout_back s X t Y hs ht q,readout_back s X t Y hs ht p,
    (Prod.mk.inj (Prod.mk.inj e).1).2]
  rw [abs_le]
  push_cast
  constructor <;> linarith [abs_le.mp h',abs_le.mp (hy p.2 i),abs_le.mp (hy q.2 i)]

omit [Fintype Ω] in
lemma recover_suffix (hs : ∀ x i, s x i ≠ 0) (x : Ω) :
    signal ν t Y ≤ CE ν t (fun y => tag (readout s X t Y (x,y))) + fee I (2*1+1) := by
  refine CE_upper' _ _ _ _ ?_
  refine close_fee ν (finer t (fun y => tag (readout s X t Y (x,y))))
    (fun y => Y y / t y) (n:=1) ?_
  intro y z _ _ e i
  have h := same_cell (x:=readout s X t Y (x,z) i) (y:=readout s X t Y (x,y) i)
    (congrFun (Prod.mk.inj e).2 i)
  simp only [Pi.div_apply]
  rw [readout_front s X t Y hs x z,readout_front s X t Y hs x y,
    (Prod.mk.inj e).1,sub_sub_sub_cancel_right,Nat.cast_one]
  exact h

def seriesFee (I : Type*) [Fintype I] (M : ℕ) :=
  fee I (2*(1+2*M)+1) + fee I (2*1+1)

lemma seriesFee_nn (I : Type*) [Fintype I] (M : ℕ) : 0 ≤ seriesFee I M := by
  unfold seriesFee fee
  exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])))
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

theorem series_bound (hs : ∀ x i, s x i ≠ 0) (ht : ∀ y i, t y i ≠ 0)
    (hu : ∀ y i, |t y i| ≤ 1) {M : ℕ} (hy : ∀ y i, |Y y i| ≤ (M:ℝ)) :
    signal μ s X + signal ν t Y ≤
      signal (indep μ ν) (mulSc s t) (series s X Y) + seriesFee I M := by
  let g := tags (readout s X t Y)
  have h := join_bound μ ν s t (fun x => grid (s x) (X x)) (mulSc s t) g
    (by intro p q e e'; simp only [mulSc,e,e']) (recover_prefix μ s X ν t Y hs ht hu hy)
  have he := mean_mono μ (recover_suffix s X ν t Y hs)
  rw [mean_add,mean_const,mean_const] at he
  unfold seriesFee
  change _ ≤ CE (indep μ ν) (mulSc s t) g + _
  unfold signal at *
  unfold g tags at *
  linarith

end DiagonalDimension
