import PadicOverlap.Cell

/-! Randomizing the sampling offset prevents concentration in one class of the block grid. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

/-- Grid starts i*n and extra shifts b*r that hit the mask E at digit t.
We exclude negative shifted positions rather than truncate them to zero. -/
def hits (M n b t : ℕ) (E : Finset ℕ) :=
  univ.filter fun x : Fin M × Fin n =>
    b*x.2.val ≤ x.1.val*n+t ∧ x.1.val*n+t-b*x.2.val ∈ E

lemma quotient_unique {i i' r r' n t b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (h₁ : b*r ≤ i*n+t) (h₂ : b*r' ≤ i'*n+t)
    (he : i*n+t-b*r = i'*n+t-b*r') (hq : b*r/n = b*r'/n) : i = i' ∧ r = r' := by
  have h := Nat.mod_add_div (b*r) n
  rw [hq] at h
  have h' := Nat.mod_add_div (b*r') n
  have ht := Nat.mod_lt (b*r) hn
  have ht' := Nat.mod_lt (b*r') hn
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hlt|heq|hgt
    · have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hle
      omega
    · exact heq
    · have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hle
      omega
  subst i'
  exact ⟨rfl, Nat.mul_left_cancel hb (by omega)⟩

theorem hits_card (M n b t : ℕ) (E : Finset ℕ) (hb : 0 < b) :
    (hits M n b t E).card ≤ E.card * b := by
  let tag (x : Fin M × Fin n) := (x.1.val*n+t-b*x.2.val, b*x.2.val/n)
  rw [show E.card * b = (E ×ˢ range b).card by simp]
  refine card_le_card_of_injOn tag ?_ ?_
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨h.2, mem_range.mpr ((Nat.div_lt_iff_lt_mul
      (Nat.zero_lt_of_lt x.2.isLt)).mpr (Nat.mul_lt_mul_of_pos_left x.2.isLt hb))⟩
  · intro x hx y hy he
    have h := quotient_unique (Nat.zero_lt_of_lt x.2.isLt) hb
      (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
      (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

end PadicOverlap
