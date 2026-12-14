import BlockDescent.Partial

/-! The residual kernel has the exact size required to append one final row. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {p q n k : ℕ} {F : Probe H A C} {S T : Submodule ℤ A}

variable {w : Fin k → Fin n → H}

lemma residual_dvd [Finite A] [Finite C] {R : ℕ}
    (e : Nat.card A^n = Nat.card (Total F)^k * R) (w : Fin k → Fin n → H) :
    R ∣ Nat.card (act F w).ker := by
  let g : (Fin n → A) →ₗ[ℤ] (Fin k → Total F) := {
    toFun x j := ⟨act F w x j,by
      rw [act_apply]
      exact Submodule.sum_mem _ fun i _ => reach_mem F (w j i)
        (show x i ∈ (⊤ : Submodule ℤ A) from trivial)⟩
    map_add' := by intro x y; ext; simp
    map_smul' := by intro a x; ext; simp }
  have h : g.ker = (act F w).ker := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hg
      exact funext fun i => congrArg Subtype.val (congrFun hg i)
    · intro hg
      exact funext fun i => Subtype.ext (congrFun hg i)
  have H₁ := card_linear g
  rw [h,Nat.card_fun,Nat.card_fin,e] at H₁
  have H₂ := g.range.card_eq_card_quotient_mul_card
  rw [Nat.card_fun,Nat.card_fin] at H₂
  rw [H₂,mul_comm _ R,mul_comm (Nat.card g.range),←mul_assoc] at H₁
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α:=g.range))
  rw [← H₁]
  exact mul_dvd_mul_right (dvd_mul_right R _) _

lemma nonzero_count (B : Type*) [Zero B] [Finite B] :
    Nat.card {x : B // x ≠ 0} + 1 = Nat.card B := by
  classical
  letI := Fintype.ofFinite B
  have p : 0 < Fintype.card B := Fintype.card_pos
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (fun x : B => x = 0),Fintype.card_subtype_eq]
  omega

lemma residual_card [Finite A] [Finite C] {R : ℕ}
    (e : Nat.card A^n = Nat.card (Total F)^k * R)
    (full : ∀ x, x ≠ 0 → act F w x = 0 → Full F x w)
    (bound : Nat.card {x // Full F x w} + 1 < 2*R) :
    Nat.card (act F w).ker = R := by
  let g (x : {x : (act F w).ker // x ≠ 0}) : {x // Full F x w} :=
    ⟨x.val.val,full _ (fun he => x.property (Subtype.ext he)) x.val.property⟩
  have hi : Injective g := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun t : {x // Full F x w} => t.val) he))
  apply Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' (residual_dvd e w)
  rw [←nonzero_count (act F w).ker]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.card_le_card_of_injective g hi) 1) bound

end
end BlockDescent
