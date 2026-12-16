import Pruning.Mass

/-! The budget for one row of a pair kernel. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical

theorem row_bound {I : Type} [Fintype I] {a T y b : ℝ}
    (ha : 0 < a) (hu : a < 1) (hb : 0 ≤ b) (h : y ≤ T)
    (i : I) (p f : I → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = y)
    (diagonal : a * f i ≤ b * (T^(1-a) * (p i)^a))
    (other : ∀ j, i ≠ j → f j ≤ b * p j) :
    a * (∑ j, f j) ≤ b * (T^(1-a) * y^a) := by
  have hiy : p i ≤ y := (single_le_sum (f:=p) (fun j _ => hp j)
    (mem_univ i)).trans_eq hs
  have h1 : ∑ j ∈ univ.erase i, f j ≤ b * (y-p i) := by
    rw [← hs, ← sum_erase_eq_sub (mem_univ i),mul_sum]
    exact sum_le_sum fun j hj => other j (mem_erase.mp hj).1.symm
  rw [← add_sum_erase _ f (mem_univ i),mul_add]
  refine (add_le_add diagonal (mul_le_mul_of_nonneg_left h1 ha.le)).trans ?_
  rw [mul_left_comm a b,← mul_add]
  exact mul_le_mul_of_nonneg_left (scaled_absorb ha hu (hp i) hiy h) hb

theorem diagonal_bound {a g x y p q b : ℝ}
    (hg : 0 ≤ g) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h1 : g * p ≤ q) (h2 : a * y ≤ b * (p * x)) :
    a * (g * y) ≤ b * (q * x) := by
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left h2 hg).trans ?_
  rw [mul_left_comm g b,← mul_assoc g p]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hx) hb

variable {I X : Type} [Fintype I]

noncomputable section

def graft (d : X → I) (G : Mix (I → ℝ)) (V : Mix (I → X → ℝ)) : Mix (X → ℝ) :=
  G.bind (fun g => V.map (pack d g))

omit [Fintype I] in
theorem graft_mean (d : X → I) {G : Mix (I → ℝ)} {V : Mix (I → X → ℝ)}
    (e : ∀ i, G.avg (fun g => g i) = 1) (x : X) :
    (graft d G V).avg (fun ν => ν x) = V.avg (fun v => v (d x) x) := by
  simp only [graft,Mix.bind_avg,Mix.map_avg,pack,Mix.left,Mix.right,e,one_mul]

theorem graft_pair {d : X → I} {μ : X → ℝ}
    (G : Mix (I → ℝ)) {V : Mix (I → X → ℝ)}
    (hv : V.all (fun v => ∀ i, Good (cut d μ i) (v i))) (x : X) (s : Finset X) :
    (graft d G V).avg (fun ν => ν x * mass ν s) =
      ∑ j, G.avg (fun g => g (d x) * g j) *
           V.avg (fun v => v (d x) x * mass (v j) s) := by
  let T := fun (g : I → ℝ) (v : I → X → ℝ) (j : I) =>
     (g (d x)*g j) * (v (d x) x * mass (v j) s)
  have step (g : I → ℝ) :
     V.avg (fun v => pack d g v x * mass (pack d g v) s) =
     ∑ j, (g (d x)*g j)*V.avg (fun v => v (d x) x * mass (v j) s) := by
    trans V.avg (fun v => ∑ j, T g v j)
    · apply Mix.cong hv
      intro v h
      rw [mass_pack g h,mul_sum]
      exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
    rw [Mix.sum V univ (T g)]
    simp only [T,Mix.left]
  simp only [graft,Mix.bind_avg,Mix.map_avg,step]
  rw [Mix.sum G univ (fun g j => (g (d x)*g j)*
         V.avg (fun v => v (d x) x * mass (v j) s))]
  simp only [Mix.right]
end

end Pruning
