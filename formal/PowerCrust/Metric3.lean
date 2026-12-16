import PowerCrust.Analytic3
import PowerCrust.Align
import Mathlib.Data.Real.Sqrt

/-! Euclidean distance and global regularity estimates. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

def eu (x y : E) : ℝ :=
  Real.sqrt ((x.1-y.1)^2+(x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2)

lemma eu_compare (x y : E) : dist x y ≤ eu x y ∧ eu x y ≤ 2*dist x y := by
  have hs : 0 ≤ eu x y := Real.sqrt_nonneg _
  have he : eu x y ^ 2 = (x.1-y.1)^2+(x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2 :=
    Real.sq_sqrt (by positivity)
  obtain ⟨e1,e2,e3⟩ := components x y
  have h1 := sq_le_sq.mpr (e1.trans (le_abs_self (dist x y)))
  have h2 := sq_le_sq.mpr (e2.trans (le_abs_self (dist x y)))
  have h3 := sq_le_sq.mpr (e3.trans (le_abs_self (dist x y)))
  constructor
  · rw [bound]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2.1-y.2.1),sq_nonneg (x.2.2-y.2.2)]
  · nlinarith [dist_nonneg (x:=x) (y:=y)]

lemma eu_bounds (f : E → E) (h1 : ∀ a b, dist (f a) (f b) ≤ dist a b / 8)
    (h2 : ∀ a b, dist a b ≤ 65536*dist (f a) (f b)) (x y : E) :
    eu x y ≤ 131072 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4 := by
  constructor <;> linarith [eu_compare x y,eu_compare (f x) (f y),h1 x y,h2 x y]

lemma global_bounds :
    ∀ f ∈ ({F,G} : Set (E → E)), Function.Surjective f ∧
      (∀ x, AnalyticAt ℝ f x) ∧
        ∀ x y, eu x y ≤ 131072 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4 := by
  intro f hf
  have he : f = F ∨ f = G := hf
  rcases he with rfl|rfl
  · exact ⟨onto3.1,F_analytic,eu_bounds F F_contract F_reverse⟩
  exact ⟨onto3.2,G_analytic,eu_bounds G G_contract G_reverse⟩

lemma far (z : E) : ∃ w ∈ K, 1/16 ≤ eu z w := by
  have hg := cube_gap origin_mem origin_mem
  have h : 1/8 ≤ dist (F 0) (G 0) :=
    calc
      _ ≤ (G 0).2.2-(F 0).2.2 := hg
      _ ≤ |(F 0).2.2-(G 0).2.2| := by rw [abs_sub_comm];exact le_abs_self _
      _ ≤ dist (F 0) (G 0) := (components _ _).2.2
  have ht := dist_triangle (F 0) z (G 0)
  rw [dist_comm (F 0) z] at ht
  by_cases hp : 1/16 ≤ eu z (F 0)
  · exact ⟨F 0,K_left K_start,hp⟩
  exact ⟨G 0,K_right K_start,by linarith [(eu_compare z (F 0)).1,(eu_compare z (G 0)).1]⟩
end

end PowerCrust
