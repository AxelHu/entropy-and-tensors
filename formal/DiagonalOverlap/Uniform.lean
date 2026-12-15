import DiagonalOverlap.Mean

/-! Uniform choices and the first two cylinder moments of an independent list. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {A I : Type*} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]

def uniform (A : Type*) [Fintype A] [Nonempty A] : Law A where
  p _ := (Fintype.card A : ℝ)⁻¹
  nn _ := by positivity
  total := by
    have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
    simp [nsmul_eq_mul, h]

def hit (i j : A) : ℝ := if i = j then 1 else 0

omit [Fintype A] [Nonempty A] in
lemma hit_values (i j : A) : hit i j = 0 ∨ hit i j = 1 := by
  by_cases h : i = j <;> simp [hit,h]

lemma uni_hit (i : A) : mean (uniform A) (hit i) = (Fintype.card A : ℝ)⁻¹ := by
  simp [mean, uniform, hit, mul_ite]

lemma iid_hit (i : I) (a : A) :
    mean (iid I (uniform A)) (fun z => hit a (z i)) = (Fintype.card A : ℝ)⁻¹ :=
  ((uniform A).iid_one (hit a) i).trans (uni_hit a)

lemma iid_two_hits (i j : I) (hne : i ≠ j) (a b : A) :
    mean (iid I (uniform A)) (fun z => hit a (z i) * hit b (z j)) =
      ((Fintype.card A : ℝ)⁻¹)^2 := by
  let ν := uniform A
  let f (k : I) (x : A) :=
    (if i = k then hit a x else 1) * (if j = k then hit b x else 1)
  let p := (Fintype.card A : ℝ)⁻¹
  have hx (z : I → A) : ∏ k, f k (z k) = hit a (z i) * hit b (z j) := by
    simp only [f, prod_mul_distrib, Fintype.prod_ite_eq]
  have he (k : I) : mean ν (f k) = (if i = k then p else 1) * (if j = k then p else 1) := by
    by_cases hi : i = k
    · simp [f, hi, show j ≠ k from fun hj => hne (hi.trans hj.symm), ν, uni_hit, p]
    by_cases hj : j = k
    · simp [f, hi, hj, ν, uni_hit, p]
    simp [f, hi, hj, mean_const]
  have h := product_test (α := fun _ : I => A) (fun _ => ν) f
  change mean (iid I ν) (fun z => ∏ k, f k (z k)) = ∏ k, mean ν (f k) at h
  simp_rw [hx, he] at h
  rw [prod_mul_distrib, Fintype.prod_ite_eq, Fintype.prod_ite_eq, ← sq] at h
  exact h

end DiagonalOverlap
