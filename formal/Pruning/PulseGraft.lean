import Pruning.Pulse

/-! Independence between branches, negative correlations among their multipliers. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I]

theorem pulse_graft {d : X → I} {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    {B : ℝ} {t : X → ℝ} {b : I → ℝ} {u : I → X → ℝ}
    {G : Mix (I → ℝ)} {P : (I → ℝ) → Prop} (hg : G.all P)
    (gn : ∀ g, P g → ∀ i, 0 ≤ g i)
    (g1 : ∀ i, G.avg (fun g => g i) = 1)
    (g2 : ∀ i j, i ≠ j → G.avg (fun g => g i*g j) ≤ 1)
    (gg : ∀ g, P g → ∀ i, g i * b i ≤ B)
    (gu : ∀ g, P g → ∀ x s, g (d x) * (mass (cut d μ (d x)) s + u (d x) x)
                               ≤ mass (cut d μ (d x)) s + t x)
    {D : I → Mix (X → ℝ)} (k : ∀ i, Pulse (b i) (u i) (cut d μ i) (D i))
    {V : Mix (I → X → ℝ)}
    (hv : V.all (fun v => ∀ i, Good (cut d μ i) (v i) ∧ ∀ x, v i x ≤ b i * cut d μ i x))
    (v1 : ∀ i f, V.avg (fun v => f (v i)) = (D i).avg f)
    (v2 : ∀ i j, i ≠ j → ∀ f g,
          V.avg (fun v => f (v i) * g (v j)) = (D i).avg f * (D j).avg g) :
    Pulse B t μ (graft d G V) := by
  have hv' := Mix.mono hv (Q:=fun v => ∀ i, Good (cut d μ i) (v i)) (fun _ h i => (h i).1)
  constructor
  · exact Mix.comp hg fun _ g => Mix.change hv' fun _ h => pack_good (gn _ g) h
  · apply Mix.comp hg
    intro g gp
    apply Mix.change hv
    intro v h x
    unfold pack
    refine (mul_le_mul_of_nonneg_left ((h (d x)).2 x) (gn _ gp _)).trans ?_
    rw [←mul_assoc,show cut d μ (d x) x = μ x by simp [cut]]
    exact mul_le_mul_of_nonneg_right (gg _ gp _) (hp x)
  · intro x
    rw [graft_mean d g1 x,v1 (d x) (fun v => v x),(k _).mean]
    simp [cut]
  · intro x s
    rw [graft_pair G hv',← mass_cut d μ s]
    refine row_add (d x) (fun i => mass (cut d μ i) s) _ ?_ ?_
    · rw [v1 (d x) (fun v => v x * mass v s)]
      have hg' : 0 ≤ G.avg (fun g => g (d x) * g (d x)) := by
        rw [← Mix.const G 0]
        exact Mix.lower hg fun _ h => mul_nonneg (gn _ h _) (gn _ h _)
      have he := (k (d x)).pair x s
      rw [show cut d μ (d x) x = μ x by simp [cut]] at he
      refine (mul_le_mul_of_nonneg_left he hg').trans ?_
      exact scale_diag (Mix.mono hg fun g pg => ⟨gn _ pg _,gu g pg x s⟩) (g1 _) (hp x)
    · intro j hj
      rw [v2 _ _ hj (fun v => v x) (fun v => mass v s),(k _).mean,(k _).expect]
      rw [show cut d μ (d x) x = μ x by simp [cut]]
      exact mul_le_of_le_one_left
        (mul_nonneg (hp x) (mass_pos (cut_pos hp j) s)) (g2 _ _ hj)

end Pruning
