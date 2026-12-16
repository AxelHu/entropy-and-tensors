import Pruning.PulseGraft
import Pruning.Cap

/-! Attaching a lottery at a node to independent lotteries in its children. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I]

theorem assemble {d : X → I} {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    {B : ℝ} {t : X → ℝ} {b : I → ℝ} {u : I → X → ℝ}
    {G : Mix (I → ℝ)} {P : (I → ℝ) → Prop} (hg : G.all P)
    (gn : ∀ g, P g → ∀ i, 0 ≤ g i)
    (g1 : ∀ i, G.avg (fun g => g i) = 1)
    (g2 : ∀ i j, i ≠ j → G.avg (fun g => g i*g j) ≤ 1)
    (gg : ∀ g, P g → ∀ i, g i * b i ≤ B)
    (gu : ∀ g, P g → ∀ x s, g (d x) * (mass (cut d μ (d x)) s + u (d x) x)
                               ≤ mass (cut d μ (d x)) s + t x)

    {Q : I → (X → ℝ) → Prop} {R : (X → ℝ) → Prop}
    (children : ∀ i, ∃ L : Mix (X → ℝ), Pulse (b i) (u i) (cut d μ i) L ∧ L.all (Q i))
    (out : ∀ g, P g → ∀ v, (∀ i, Good (cut d μ i) (v i)) →
            (∀ i, Q i (v i)) → R (pack d g v)) :
    ∃ L : Mix (X → ℝ), Pulse B t μ L ∧ L.all R := by
  choose D k hD using children
  obtain ⟨V,hv,v1,v2⟩ := Mix.independent μ
    (fun i ν => (Good (cut d μ i) ν ∧ ∀ x, ν x ≤ b i * cut d μ i x) ∧ Q i ν) D
    (fun i => Mix.join (Mix.join (k i).good (k i).gain) (hD i))
  have hv' := Mix.mono hv (Q:=fun v => ∀ i, Good (cut d μ i) (v i) ∧
     ∀ x, v i x ≤ b i * cut d μ i x) (fun _ h i => (h i).1)
  refine ⟨graft d G V,pulse_graft hp hg gn g1 g2 gg gu k hv' v1 v2,?_⟩
  exact Mix.comp hg fun g h => Mix.change hv fun v e =>
    out g h v (fun i => (e i).1.1) (fun i => (e i).2)

end Pruning
