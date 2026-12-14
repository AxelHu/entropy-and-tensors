import BlockDescent.Append
import BlockDescent.Tight

/-! An indecomposable Hall demand admits an exact block matrix. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {p q n k : ℕ} {F : Probe H A C} {S T : Submodule ℤ A}

lemma gather {w : Fin k → Fin n → H}
    (h : Solves (inside F S) w) (g : Solves (outside F S) w) : Solves F w := by
  rw [solves_iff] at h g ⊢
  intro x hx
  have hz (i : Fin n) : S.mkQ (x i) = 0 := by
    apply g (fun t => S.mkQ (x t)) _ i
    intro j
    simp only [out_mk,←map_sum,hx,map_zero]
  exact fun i => congrArg (fun t : S => t.val)
    (h (fun t => ⟨x t,(Submodule.Quotient.mk_eq_zero S).mp (hz t)⟩) hx i)

lemma card_max : Nat.card (⊤ : Submodule ℤ A) = Nat.card A :=
  Nat.card_congr Submodule.topEquiv.toEquiv

variable [Finite A] [Finite C] [Finite H]

theorem indecomposable (hp : 0 < p) (hq : 0 < q)
    (hall : Hall F p q) (strict : Strict F p q) :
    Attain (H:=H) (p:=p) (q:=q) (fun _ w => Solves F w) := by
  cases subsingleton_or_nontrivial A with
  | inl h => exact ⟨0,fun _ _ => ⟨0,fun _ _ _ => Subsingleton.elim _ _⟩⟩
  | inr h =>
    rcases (hall ⊤).eq_or_lt with he|hgt
    · rw [card_max] at he
      have hr : 1 < Nat.card (Total F) := by
        apply (Nat.pow_lt_pow_iff_left hq.ne').mp
        rw [one_pow]
        exact he ▸ Nat.one_lt_pow hp.ne' (Finite.one_lt_card (α:=A))
      obtain ⟨b,hb⟩ := discount F p hq (8 * Nat.card (Submodule ℤ A))
      refine ⟨b,fun r h => ?_⟩
      obtain ⟨r0,Hr⟩ := hb r h
      have pos : 1 ≤ q*r := Nat.mul_pos hq r0
      have dec : Nat.card A ^ (p*r) =
          Nat.card (Total F) ^ (q*r-1) * Nat.card (Total F) := by
        rw [←pow_succ,Nat.sub_add_cancel pos,pow_mul,he,←pow_mul]
      obtain ⟨w,full,bound⟩ := find_partial hr dec (fun S hn ht => Hr S (strict S hn ht))
      have aux := append full (residual_card dec full bound)
      rw [Nat.sub_add_cancel pos] at aux
      exact aux
    · apply slack hq
      intro D dn
      by_cases dt : D = ⊤
      · subst D; exact hgt
      · exact strict D dn dt

end
end BlockDescent
