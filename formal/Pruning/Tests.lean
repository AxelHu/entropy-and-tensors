import Pruning.Family

/-! Integrating the marked estimate against arbitrary families of nonnegative tests. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

variable {X S : Type} [Fintype X] [Fintype S]

noncomputable section

def energy (w : X → S → ℝ) (U : X → S → Finset X) (μ : X → ℝ) :=
  ∑ x, ∑ i, w x i * (μ x * mass μ (U x i))

def cost (w : X → S → ℝ) (U : X → S → Finset X) (μ : X → ℝ) (a : ℝ) :=
  ∑ x, ∑ i, w x i * (μ x * mass μ (U x i)^a)

theorem cost_nonneg {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (a : ℝ) {w : X → S → ℝ}
    (hw : ∀ x i, 0 ≤ w x i) (U : X → S → Finset X) : 0 ≤ cost w U μ a :=
  sum_nonneg fun x _ => sum_nonneg fun i _ =>
    mul_nonneg (hw x i) (mul_nonneg (hp x) (Real.rpow_nonneg (mass_pos hp _) a))

theorem energy_zero {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (he : mass μ univ = 0)
    (w : X → S → ℝ) (U : X → S → Finset X) : energy w U μ = 0 := by
  have hz (x : X) : μ x = 0 := by
    exact le_antisymm ((single_le_sum (f:=μ) (fun i _ => hp i) (mem_univ x)).trans_eq he) (hp x)
  simp [energy,hz]

theorem energy_scale (μ : X → ℝ) (w : X → S → ℝ) (U : X → S → Finset X) (t : ℝ) :
    energy w U (fun x => μ x/t) = energy w U μ / t^2 := by
  unfold energy mass
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [← sum_div,sq,div_mul_div_comm,← mul_div_assoc]

theorem energy_avg {μ : X → ℝ} {a : ℝ} {L : Mix (X → ℝ)}
    (h : Kernel a μ L) (hu : mass μ univ = 1) {w : X → S → ℝ}
    (hw : ∀ x i, 0 ≤ w x i) (U : X → S → Finset X) :
    a * L.avg (energy w U) ≤ cost w U μ a := by
  let T := fun (ν : X → ℝ) x i => w x i * (ν x * mass ν (U x i))
  change a * L.avg (fun ν => ∑ x, ∑ i, T ν x i) ≤ ∑ x, ∑ i, _
  rw [Mix.sum L univ (fun ν x => ∑ i, T ν x i),mul_sum]
  apply sum_le_sum
  intro x _
  rw [Mix.sum L univ (fun ν i => T ν x i),mul_sum]
  apply sum_le_sum
  intro i _
  dsimp only [T]
  rw [Mix.left,mul_left_comm]
  have hh := h.pair x (U x i)
  rw [hu,Real.one_rpow,one_mul] at hh
  exact mul_le_mul_of_nonneg_left hh (hw x i)

theorem second_total {μ : X → ℝ} {a : ℝ} {L : Mix (X → ℝ)}
    (h : Kernel a μ L) (hu : mass μ univ = 1) :
    1 ≤ L.avg (fun ν => (mass ν univ)^2) := by
  have ht : L.avg (fun ν => 2*mass ν univ + -1) ≤ L.avg (fun ν => (mass ν univ)^2) :=
    Mix.lower h.good (fun ν _ => by nlinarith [sq_nonneg (mass ν univ - 1)])
  rw [Mix.add,Mix.left,Mix.const,h.expect,hu] at ht
  linarith
end

end Pruning
