import RankGap.Frame

/-! # An eighth observation coupling the two characteristics -/
namespace RankGap
noncomputable section
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
local notation "S" => Submodule K V

def charge (U D V' : S) : ℝ := loss (U ⊓ (D ⊔ V')) D

lemma charge_eq (U D V' : S) :
    charge U D V' = r (D ⊔ V') - r D - r (U ⊔ (D ⊔ V')) + r (U ⊔ D) := by
  rw [charge,loss,inf_assoc,inf_eq_right.mpr (show D ≤ D ⊔ V' from le_sup_left)]
  linarith only [modlaw U (D ⊔ V'),modlaw U D]

def probe (A B C D E F G H : S) : ℝ :=
  r (H ⊓ (A ⊔ B)) + r (H ⊓ C) + r (H ⊓ G) + 2 * r (H ⊓ (D ⊔ E ⊔ F)) -
  r (H ⊓ D) - r (H ⊓ (A ⊔ C)) - 2 * r H - loss F (D ⊔ E)

def evenTax (A B D E F G : S) : ℝ :=
  (r F - r G + r (G ⊓ A) + loss G (F ⊔ A)) + charge (A ⊔ B) D E + r (G ⊓ (D ⊔ E))

def oddTax (A B C D E G H : S) : ℝ :=
  (r B - r G + r (G ⊓ (A ⊔ C)) + loss G (A ⊔ B ⊔ C)) + r (G ⊓ (B ⊔ C)) +
  r (A ⊓ (D ⊔ E)) + r (C ⊓ G) + charge (A ⊔ B) D (C ⊔ G) + loss H (A ⊔ B ⊔ C)

private lemma excess (G F A : S) : 0 ≤ r F - r G + r (G ⊓ A) + loss G (F ⊔ A) := by
  have h := split G (F ⊔ A) A
  rw [loss_sup (F ⊔ A),sup_assoc,sup_idem] at h
  linarith only [h,subadd F A, (show loss G A = r G - r (G ⊓ A) from rfl)]

lemma even_nn (A B D E F G : S) : 0 ≤ evenTax A B D E F G :=
  add_nonneg (add_nonneg (excess G F A) (loss_nn _ _)) (nonneg _)

lemma odd_nn (A B C D E G H : S) : 0 ≤ oddTax A B C D E G H := by
  have h := excess G B (A ⊔ C)
  rw [← sup_assoc,sup_comm B A] at h
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h
    (nonneg _)) (nonneg _)) (nonneg _)) (loss_nn _ _)) (loss_nn _ _)

private lemma aux (A B : S) : loss (A ⊔ B) A = loss B A := by
  rw [loss,inf_eq_right.mpr le_sup_left,loss_sup,sup_comm B]

private lemma even_case (ht : (2 : K) = 0) (A B C D E F G H : S) :
    probe A B C D E F G H ≤ penalty A B C D E F G + evenTax A B D E F G := by
  have h₁ := add_r H (A ⊔ B) (D ⊔ E ⊔ F)
  have h₂ := restrict_r (H ⊓ (A ⊔ B)) (D ⊔ E ⊔ F) (D ⊔ E)
  rw [aux _ _, inf_assoc H, inf_assoc H] at h₂
  have h₃ := restrict_r H ((A ⊔ B) ⊓ (D ⊔ E)) D
  have h₄ := add_r H G (D ⊔ E ⊔ F)
  have h₅ := mono (show H ⊓ (G ⊓ (D ⊔ E ⊔ F)) ≤ G ⊓ (D ⊔ E ⊔ F) from inf_le_right)
  have h₆ := restrict_r G (D ⊔ E ⊔ F) (D ⊔ E)
  rw [aux _ _] at h₆
  have h₇ := mono (show H ⊓ C ≤ H ⊓ (A ⊔ C) from inf_le_inf le_rfl le_sup_right)
  unfold probe evenTax charge
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,even_bound ht A B C D E F G,loss_nn G (F ⊔ A)]

private lemma odd_case (ht : (2 : K) ≠ 0) (A B C D E F G H : S) :
    probe A B C D E F G H ≤ penalty A B C D E F G + oddTax A B C D E G H := by
  have h₁ := inf_add H C G
  have h₂ := add_r H (A ⊔ B) (C ⊔ G)
  have h₃ := mono (show H ⊓ (A ⊔ B) ⊓ (C ⊔ G) ≤ H ⊓ (A ⊔ B) ⊓ (D ⊔ (C ⊔ G)) from
    inf_le_inf le_rfl le_sup_right)
  rw [inf_assoc H,inf_assoc H] at h₃
  have h₄ := restrict_r H ((A ⊔ B) ⊓ (D ⊔ (C ⊔ G))) D
  have h₅ := mono (show H ⊓ (D ⊔ E ⊔ F) ≤ H from inf_le_left)
  have h₆ := excess H B (A ⊔ C)
  rw [← sup_assoc,sup_comm B A] at h₆
  unfold probe oddTax charge
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,odd_bound ht A B C D E F G,
    nonneg (G ⊓ (A ⊔ C)),loss_nn G (A ⊔ B ⊔ C)]

theorem estimate_probe (A B C D E F G H : S) :
    probe A B C D E F G H ≤ penalty A B C D E F G + evenTax A B D E F G +
      oddTax A B C D E G H := by
  by_cases ht : (2 : K) = 0
  · linarith only [even_case ht A B C D E F G H,odd_nn A B C D E G H]
  · linarith only [odd_case ht A B C D E F G H,even_nn A B D E F G]

end
end RankGap
