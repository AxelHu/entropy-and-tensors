import LocalTriple.Realize

/-! # Factorizations at the width threshold -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K]

lemma small_width {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : ¬ (a+1)*(b+1) < 2*a*b) : (a = 2 ∧ b ≤ 3) ∨ (b = 2 ∧ a ≤ 3) := by
  rw [not_lt] at h
  by_cases ea : a = 2
  · subst a;left;exact ⟨rfl,by nlinarith⟩
  by_cases eb : b = 2
  · subst b;right;exact ⟨rfl,by nlinarith⟩
  have hua : 3 ≤ a := by omega
  have hub : 3 ≤ b := by omega
  have p := Nat.mul_le_mul_left b hua
  nlinarith

lemma large_index {Y : Subgroup K} (h : Y ≠ ⊤) : 2 ≤ Y.index := by
  have n : Y.index ≠ 1 := mt index_eq_one.mp h
  have p : 0 < Y.index := Nat.card_pos (α := K ⧸ Y)
  omega

lemma narrow {Y Z : Subgroup K} (n : ¬ Wide K) (hy : Y ≠ ⊤) (hz : Z ≠ ⊤)
    (h : Nat.card K * Nat.card (Y ⊓ Z : Subgroup K) = Nat.card Y * Nat.card Z) :
    (Y.index = 2 ∧ Z.index ≤ 3) ∨ (Z.index = 2 ∧ Y.index ≤ 3) :=
  small_width (large_index hy) (large_index hz) (fun w =>
    n ⟨⊤,Y,Z,le_top,le_top,by rwa [card_top],by rwa [relIndex_top_right,relIndex_top_right]⟩)

lemma narrow_prime_power {p a b : ℕ} (hp : p.Prime)
    (e : p ∣ a) (f : p ∣ b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : (a = 2 ∧ b ≤ 3) ∨ (b = 2 ∧ a ≤ 3)) :
    p = 2 ∧ a = 2 ∧ b = 2 := by
  have p₂ : p = 2 := by
    have p' : p ∣ 2 := by rcases h with h|h;exact h.1 ▸ e;exact h.1 ▸ f
    have hpl := Nat.le_of_dvd (by decide : 0 < 2) p'
    exact le_antisymm hpl hp.two_le
  subst p
  omega

end LocalTriple
