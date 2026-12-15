import ExteriorSieve.Boundary
import Mathlib.Data.Fintype.Powerset

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} {s t : Finset ι} {f : Finset ι → ℝ} {i : ι}

variable [Fintype ι] {G : Finset ι → Prop}

def avg (p f : Finset ι → ℝ) := ∑ s, p s * f s

def hit (p : Finset ι → ℝ) (t : Finset ι) :=
  ∑ s, if t ⊆ s then p s else 0

def flux (G : Finset ι → Prop) (p : Finset ι → ℝ) :=
  ∑ e : Edge ι, if boundary G e then (3:ℝ)^e.1.card * hit p (enlarged e) else 0

lemma avg_transpose {J : Type} [Fintype J] (p : Finset ι → ℝ)
    (A : J → Finset ι) (w : J → ℝ) :
    avg p (fun s => ∑ i, if A i ⊆ s then w i else 0) =
    ∑ i, w i * hit p (A i) := by
  unfold avg hit
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro s _
  split
  · exact mul_comm _ _
  · simp

lemma avg_stop (p f : Finset ι → ℝ) :
    avg p (stop G f) = ∑ t, if G t then delta f t * hit p t else 0 := by
  have e : stop G f =
      fun s => ∑ t, if t ⊆ s then (if G t then delta f t else 0) else 0 :=
    funext fun s => (all_subsets _ s).symm
  rw [e,avg_transpose p (fun t : Finset ι => t) (fun t => if G t then delta f t else 0)]
  apply sum_congr rfl
  intro t _
  simp [ite_mul]

lemma avg_charge (p : Finset ι → ℝ) :
    avg p (charge G) = flux G p := by
  have e : charge G = fun s =>
      ∑ t, if enlarged t ⊆ s then (if boundary G t then (3:ℝ)^t.1.card else 0) else 0 := by
    funext s
    apply sum_congr rfl
    intro t _
    by_cases h : boundary G t <;> simp [h]
  rw [e,avg_transpose]
  apply sum_congr rfl
  intro t _
  simp [ite_mul]

lemma avg_error {p : Finset ι → ℝ} (hp : ∀ s, 0 ≤ p s)
    (her : ∀ {u v}, u ⊆ v → G v → G u) (h0 : G ∅)
    (hf : ∀ t, |f t| ≤ 1) :
    |avg p f - avg p (stop G f)| ≤ 2 * flux G p := by
  rw [←avg_charge]
  unfold avg
  rw [←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s _
  rw [←mul_sub, abs_mul,abs_of_nonneg (hp s),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (point_error her h0 hf s) (hp s)

/-- A stopped comparison inequality: the joint inclusion probabilities
need agree only up to the first exit, not through any fixed moment order. -/
theorem sieve {p q : Finset ι → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (her : ∀ {u v}, u ⊆ v → G v → G u) (h0 : G ∅)
    (eq : ∀ t, G t → hit p t = hit q t) (hf : ∀ t, |f t| ≤ 1) :
    |avg p f - avg q f| ≤ 2 * (flux G p + flux G q) := by
  have same : avg p (stop G f) = avg q (stop G f) := by
    rw [avg_stop,avg_stop]
    apply sum_congr rfl
    intro t _
    split
    next ht => rw [eq t ht]
    next => rfl
  have left := avg_error hp her h0 hf
  have right := avg_error hq her h0 hf
  rw [same] at left
  rw [←sub_sub_sub_cancel_right (avg p f) (avg q f) (avg q (stop G f)),mul_add]
  exact (abs_sub _ _).trans (add_le_add left right)

end ExteriorSieve
end
