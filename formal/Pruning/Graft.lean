import Pruning.Row

/-! Grafting preserves the marked-point bound without compounding the constant. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

noncomputable section

def weights (d : X → I) (μ : X → ℝ) (i : I) := mass (cut d μ i) univ

omit [Fintype I] in
theorem weights_mono (d : X → I) {μ ν : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h : Good μ ν)
    {i : I} (hi : 0 < weights d ν i) : 0 < weights d μ i := by
  by_contra! hz
  have hn (x : X) : cut d μ i x ≤ 0 := by
    exact (single_le_sum (f:=cut d μ i) (fun j _ => cut_pos hμ i j)
      (mem_univ x)).trans hz
  have hq : weights d ν i ≤ 0 := by
    apply sum_nonpos
    intro x _
    by_cases hx : d x = i
    · have he := (h x).2 (le_antisymm (by simpa [cut,hx] using hn x) (hμ x))
      simp [cut,hx,he]
    simp [cut,hx]
  exact hi.not_ge hq

theorem graft_kernel {d : X → I} {μ : X → ℝ} {a : ℝ} (hp : ∀ x, 0 ≤ μ x)
    (ha : 0 < a) (hu : a < 1)
    {G : Mix (I → ℝ)} (hg : G.all (fun g => ∀ i, 0 ≤ g i))
    (g1 : ∀ i, G.avg (fun g => g i) = 1)
    (g2 : ∀ i j, i ≠ j → G.avg (fun g => g i*g j) ≤ 1)
    (g3 : ∀ i, G.avg (fun g => g i*g i) * (weights d μ i)^(1-a) ≤ mass μ univ^(1-a))
    {D : I → Mix (X → ℝ)} (k : ∀ i, Kernel a (cut d μ i) (D i))
    {V : Mix (I → X → ℝ)}
    (hv : V.all (fun v => ∀ i, Good (cut d μ i) (v i)))
    (v1 : ∀ i f, V.avg (fun v => f (v i)) = (D i).avg f)
    (v2 : ∀ i j, i ≠ j → ∀ f g,
          V.avg (fun v => f (v i) * g (v j)) = (D i).avg f * (D j).avg g) :
    Kernel a μ (graft d G V) := by
  constructor
  · exact Mix.comp hg fun _ g => Mix.change hv fun _ h => pack_good g h
  · intro x
    rw [graft_mean d g1 x,v1 (d x) (fun v => v x),(k _).mean]
    simp [cut]
  · intro x s
    rw [graft_pair G hv]
    refine row_bound ha hu (hp x) (mass_le hp s) (d x)
      (fun i => mass (cut d μ i) s) _ (fun i => mass_pos (cut_pos hp i) s)
      (mass_cut d μ s) ?_ ?_
    · rw [v1 (d x) (fun v => v x * mass v s)]
      have hg' : 0 ≤ G.avg (fun g => g (d x) * g (d x)) := by
        rw [← Mix.const G 0]
        exact Mix.lower hg fun _ h => mul_nonneg (h _) (h _)
      refine diagonal_bound hg' (Real.rpow_nonneg (mass_pos (cut_pos hp (d x)) s) a)
        (hp x) (g3 _) ?_
      have he := (k (d x)).pair x s
      rw [show cut d μ (d x) x = μ x by simp [cut]] at he
      exact he
    · intro j hj
      rw [v2 _ _ hj (fun v => v x) (fun v => mass v s),(k _).mean,(k _).expect]
      rw [show cut d μ (d x) x = μ x by simp [cut]]
      exact mul_le_of_le_one_left
        (mul_nonneg (hp x) (mass_pos (cut_pos hp j) s)) (g2 _ _ hj)
end

end Pruning
