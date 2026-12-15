import DiagonalDimension.Uniqueness

/-! Zero-probability letters may be deleted without changing the fixed point, entropy or exponents. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable (μ : Law A)

abbrev Live := {a : A // 0 < μ.p a}

lemma live_sum {M : Type*} [AddCommMonoid M] (f : A → M) (h : ∀ a, μ.p a = 0 → f a = 0) :
    (∑ a : Live μ, f a) = ∑ a, f a := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun a => 0 < μ.p a) f
  rw [sum_eq_zero (s:=univ) (f:=fun x : {a // ¬ 0 < μ.p a} => f x.1)
    (fun a _ => h a.1 (le_antisymm (le_of_not_gt a.2) (μ.nn a.1))),add_zero] at he
  exact he

def positiveLaw : Law (Live μ) where
  p := fun a => μ.p a
  nn := fun a => a.2.le
  total := (live_sum μ μ.p (fun _ h => h)).trans μ.total

lemma live_mean (f : A → ℝ) :
    mean (positiveLaw μ) (fun a => f a) = mean μ f :=
  live_sum μ (fun a => μ.p a * f a) (by intro a ha; simp [ha])

variable (r b : A → I → ℝ) (hp : ∀ a i, 0 < |r a i|) (hc : ∀ a i, |r a i| < 1)

def positiveSystem (hp : ∀ a i, 0 < |r a i|) (hc : ∀ a i, |r a i| < 1) : DIFS (Live μ) I where
  μ := positiveLaw μ
  pos := fun a => a.2
  r := fun a => r a
  b := fun a => b a
  rpos := fun a => hp a
  rlt := fun a => hc a

def exponents (i : I) := mean μ (fun a => -Real.log |r a i|)
def letterEntropy := mean μ (fun a => -Real.log (μ.p a))

lemma system_chi : (positiveSystem μ r b hp hc).chi = exponents μ r :=
  funext fun i => live_mean μ (fun a => -Real.log |r a i|)

lemma system_entropy : (positiveSystem μ r b hp hc).h = letterEntropy μ :=
  (H_id _).trans (live_mean μ (fun a => -Real.log (μ.p a)))

lemma system_fixed [Fintype I] (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν]
    (hv : ν = Measure.sum (fun a => ENNReal.ofReal (μ.p a) • ν.map (fun x => b a + r a * x))) :
    ν = (positiveSystem μ r b hp hc).selfAffine := by
  apply DIFS.unique
  refine hv.trans ?_
  rw [Measure.sum_fintype,Measure.sum_fintype]
  exact (live_sum μ (fun a => ENNReal.ofReal (μ.p a) • ν.map (fun x => b a + r a * x))
    (by intro a ha; simp [ha])).symm

end DiagonalDimension
