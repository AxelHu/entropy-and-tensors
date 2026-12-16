import Pruning.Bill

/-! A first moment, an additive marked second-moment cost, and a pointwise growth bound. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {X : Type}
noncomputable section

structure Pulse (B : ℝ) (t μ : X → ℝ) (L : Mix (X → ℝ)) : Prop where
  good : L.all (Good μ)
  gain : L.all (fun ν => ∀ x, ν x ≤ B * μ x)
  mean : ∀ x, L.avg (fun ν => ν x) = μ x
  pair : ∀ x s, L.avg (fun ν => ν x * mass ν s)
                 ≤ μ x * (mass μ s + t x)

theorem Pulse.expect {B : ℝ} {t μ : X → ℝ} {L : Mix (X → ℝ)}
    (h : Pulse B t μ L) (s : Finset X) : L.avg (fun ν => mass ν s) = mass μ s := by
  unfold mass
  rw [Mix.sum L s (fun ν i => ν i)]
  simp [h.mean]

theorem quiet {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    {B : ℝ} (hb : 1 ≤ B) {t : X → ℝ} (ht : ∀ x, 0 ≤ t x) :
    Pulse B t μ (.sure μ) := by
  refine ⟨fun x => ⟨hp x,id⟩,fun x => le_mul_of_one_le_left (hp x) hb,fun _ => rfl,?_⟩
  exact fun x s => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ht x)) (hp x)

theorem row_add {I : Type} [Fintype I] {b t : ℝ} (i : I) (p f : I → ℝ)
    (diag : f i ≤ b * (p i + t))
    (other : ∀ j, i ≠ j → f j ≤ b * p j) :
    ∑ j, f j ≤ b * ((∑ j, p j) + t) := by
  have h1 : ∑ j ∈ univ.erase i, f j ≤ b * ∑ j ∈ univ.erase i, p j := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => other j (mem_erase.mp hj).1.symm
  rw [← add_sum_erase _ f (mem_univ i),← add_sum_erase _ p (mem_univ i)]
  refine (add_le_add diag h1).trans_eq ?_
  ring

theorem scale_diag {I : Type} {G : Mix (I → ℝ)} {i : I}
    {y q b : ℝ}
    (hg : G.all (fun g => 0 ≤ g i ∧ g i * y ≤ q))
    (e : G.avg (fun g => g i) = 1) (hb : 0 ≤ b) :
    G.avg (fun g => g i * g i) * (b * y) ≤ b * q := by
  have h : b*q = G.avg (fun g => g i * (b*q)) := by rw [Mix.right,e,one_mul]
  rw [h,← Mix.right G (fun g => g i * g i) (b*y)]
  apply Mix.lower hg
  intro g H
  rw [mul_assoc,mul_left_comm (g i) b y]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H.2 hb) H.1
end

end Pruning
