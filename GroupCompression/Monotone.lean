import GroupCompression.Canonical

/-! Restrict one coordinate at a time in the commuting probability. -/
noncomputable section
namespace GroupCompression
open Subgroup
variable {G : Type*} [Group G]

def cross (B : Subgroup G) : (Σ x : G, (clan x).subgroupOf B) ≃
    (Σ y : B, clan y.val) where
  toFun p := ⟨p.2.val,p.1,clan_iff.mpr (clan_iff.mp (mem_subgroupOf.mp p.2.property)).symm⟩
  invFun p := ⟨p.2.val,p.1,mem_subgroupOf.mpr (clan_iff.mpr (clan_iff.mp p.2.property).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite G]
lemma restrict_size (B L : Subgroup G) :
    (Nat.card L : ℝ) * (Nat.card B : ℝ) ≤
    (Nat.card G : ℝ) * (Nat.card (L.subgroupOf B) : ℝ) := by
  have h := join_bound (le_top : L ≤ ⊤) (le_top : B ≤ ⊤)
  rw [len_top,← len_within] at h
  rw [← Real.log_le_log_iff (mul_pos (pos L) (pos B)) (mul_pos (pos G) (pos _)),
    Real.log_mul (pos _).ne' (pos _).ne',Real.log_mul (pos _).ne' (pos _).ne']
  exact h

theorem cp_mono (B : Subgroup G) : (commProb G : ℝ) ≤ commProb B := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite B
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun (x : G) _ => restrict_size B (clan x))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun (y : B) _ => restrict_size B (clan y.val))
  have he (y : B) : (clan y.val).subgroupOf B = clan y := by
    ext x
    rw [mem_subgroupOf,clan_iff,clan_iff]
    exact ⟨fun h => Subtype.ext h.eq, fun h => congrArg Subtype.val h.eq⟩
  rw [← Finset.sum_mul,← Finset.mul_sum] at h₁ h₂
  simp_rw [he] at h₂
  have hd : (∑ x : G, (Nat.card ((clan x).subgroupOf B) : ℝ)) =
            ∑ y : B, (Nat.card (clan y.val) : ℝ) := by
    have hw := Nat.card_congr (cross B)
    rw [Nat.card_sigma,Nat.card_sigma] at hw
    exact_mod_cast hw
  rw [hd] at h₁
  rw [cpReal,cpReal,Nat.card_congr (splitPairs G),Nat.card_congr (splitPairs B),
    Nat.card_sigma,Nat.card_sigma,Nat.cast_sum,Nat.cast_sum,
    div_le_div_iff₀ (pow_pos (pos G) 2) (pow_pos (pos B) 2)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (pos B).le,
    mul_le_mul_of_nonneg_left h₂ (pos G).le]

end GroupCompression
