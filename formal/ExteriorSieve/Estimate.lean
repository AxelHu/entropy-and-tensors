import ExteriorSieve.Rarity

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

variable [Fintype ι] [Fintype K] [FiniteDimensional K W]
  {u L g r : ℕ} {a b : ℝ}

/-- The null-space law versus independent Bernoulli occupation of the
entire Grassmannian. The exterior degree is h+3, ambient dimension n,
site dimension r. The input cost b is an explicit one-site sum. -/
theorem grassmannian_tv (F : ι ≃ Grass K n r)
    (hw : Window (Nat.card K) n r h T u L g)
    (ha : a = (price K W r (h+3))⁻¹)
    (cost : ∀ i, a * (∑ j, (toll W (fun l => (F l).val) (h+3) i j - 1)) ≤ b)
    (f : Finset ι → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |avg (nullLaw W (fun l => (F l).val) (h+3)) f - avg (iid ι a) f| ≤
      allowance T (a*Fintype.card ι) ((census h L : ℝ)/(Nat.card K : ℝ)^g) b := by
  have hr : r = finrank K (Fin r → K) := by rw [finrank_pi,Fintype.card_fin]
  have aux (Y : Type) [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [Finite Y]
      (e : r = finrank K Y) (j : ℕ) (hj : j < T) :
      (failures (gate (fun i => (F i).val) (h+2) T) j).card * j.factorial *
      Nat.card K ^ g ≤ census h L * (Fintype.card ι) ^ j := by
    subst r
    exact rarity (W := Y) F hw hj
  exact gate_tv f hf ha hw.tn (fun i => (F i).property) (by positivity)
    (fun j hj => rarity_real Nat.card_pos (aux _ hr j hj)) cost

end ExteriorSieve
end
