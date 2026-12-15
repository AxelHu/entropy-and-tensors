import DiagonalOverlap.Mean
import PadicOverlap.EntropyBound
import PadicOverlap.Additive

/-! Pushforward masses and expectation identities for finite laws. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω)

lemma mean_le {f g : Ω → ℝ} (h : ∀ x, 0 < μ.p x → f x ≤ g x) :
    mean μ f ≤ mean μ g := by
  refine sum_le_sum fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with he | hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

lemma mean_eq {f g : Ω → ℝ} (h : ∀ x, 0 < μ.p x → f x = g x) :
    mean μ f = mean μ g :=
  le_antisymm (mean_le μ fun x hx => (h x hx).le) (mean_le μ fun x hx => (h x hx).ge)

lemma mean_sub (f g : Ω → ℝ) :
    mean μ (fun x => f x - g x) = mean μ f - mean μ g := by
  simp [mean,mul_sub,sum_sub_distrib]

lemma mean_neg (f : Ω → ℝ) :
    mean μ (fun x => -f x) = -mean μ f := by simp [mean,sum_neg_distrib]

lemma mean_div (r : ℝ) (f : Ω → ℝ) :
    mean μ (fun x => f x / r) = mean μ f / r := by simp only [div_eq_mul_inv,mean_right]

lemma mean_mul (ν : Law Γ) (f : Ω → Γ → ℝ) :
    mean μ (fun x => mean ν (f x)) = mean ν (fun y => mean μ (fun x => f x y)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma m_mono {E F : Finset Ω} (h : E ⊆ F) : μ.mass E ≤ μ.mass F :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => μ.nn x

lemma m_cap (E : Finset Ω) : μ.mass E ≤ 1 :=
  (m_mono μ (subset_univ E)).trans_eq μ.mass_univ

lemma m_congr {E F : Finset Ω} (h : ∀ x, 0 < μ.p x → (x ∈ E ↔ x ∈ F)) :
    μ.mass E = μ.mass F := by
  have hi (A : Finset Ω) : μ.mass A = ∑ x, if x ∈ A then μ.p x else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,mass]
  rw [hi,hi]
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with he | hp
  · simp [←he]
  simp only [h x hp]

def prob (key : Ω → K) (k : K) : ℝ := μ.mass (univ.filter fun x => key x = k)

lemma prob_ge (key : Ω → K) (k : K) : 0 ≤ prob μ key k := μ.mass_nn _

@[simp] lemma prob_cell (key : Ω → K) (x : Ω) :
    prob μ key (key x) = μ.mass (cell key x) := rfl

lemma prob_pos (key : Ω → K) {x : Ω} (hp : 0 < μ.p x) :
    0 < prob μ key (key x) := hp.trans_le (μ.self_le _ x)

lemma H_mean (key : Ω → K) :
    μ.H key = mean μ (fun x => -Real.log (prob μ key (key x))) := by
  simp [mean,H,sum_neg_distrib]

lemma H_ge (key : Ω → K) : 0 ≤ μ.H key := by
  rw [H_mean]
  exact mean_nn μ fun _ => neg_nonneg.mpr
    (Real.log_nonpos (μ.mass_nn _) (m_cap μ _))

@[simp] lemma H_const (k : K) : μ.H (fun _ => k) = 0 := by
  simp [H,cell]

lemma H_equiv {f : Ω → X} {g : Ω → Y}
    (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → (f x = f y ↔ g x = g y)) :
    μ.H f = μ.H g := by
  rw [H_mean,H_mean]
  refine mean_eq μ fun x hx => ?_
  rw [prob_cell,prob_cell,m_congr μ (E := cell f x) (F := cell g x)
    fun y hy => by rw [mem_cell,mem_cell,h y x hy hx]]

lemma source_sum (key : Ω → K) (f : K → ℝ) :
    mean μ (fun x => f (key x)) =
      ∑ k ∈ univ.image key, prob μ key k * f k := by
  unfold mean prob mass
  rw [←sum_fiberwise_of_maps_to (t := univ.image key) (g:=key) (fun x hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by simp only [(mem_filter.mp hx).2]

lemma prob_sum (key : Ω → K) :
    ∑ k ∈ univ.image key, prob μ key k = 1 := by
  simpa using (source_sum μ key fun _ => 1).symm

end DiagonalDimension
