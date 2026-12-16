import OscillatingBox.Blocks

/-! The peak exponent cancels exactly against vertical label compression. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def cost (n r : ℕ) := (n+4) * 2^(n+r+25)

lemma peak_le {n : ℕ} (r : ℕ) (v z : Pattern) (hw : good n (v++z))
    (hp : D (v++z) = a v + b z) :
    2^(q v + a z) * (2^(b v+r+1) * tiles n (v++z)) ≤
      2^(q (v++z)) * cost n r := by
  have hd := hw.2.1
  have h1 := b_plus_M (v++z)
  have h2 := a_le_D (v++z)
  simp only [a_app,b_app] at h1 h2
  have he : q v + a z + (b v+r+1) + (n-a (v++z)) + M (v++z) ≤
      q (v++z) + (n+r+25) := by
    rw [q_app,a_app]
    omega
  have hm := Nat.mul_le_mul_left (n+4) (Nat.pow_le_pow_right (n:=2) (by decide) he)
  rw [tiles,cost]
  simp only [pow_add] at hm ⊢
  convert hm using 1 <;> ring

lemma peak_budget {t : ℝ} {r p : ℕ} (ht : Near t r p)
    {w : Pattern} (hw : good (r^2) w) :
    Budget (r^2) (2^(q w) * cost (r^2) r) (cylinders t w) := by
  obtain ⟨v,z,rfl,hv⟩ := D_split w
  exact (cylinders_cost ht v z hw).cost (peak_le r v z hw hv)

end OscillatingBox
