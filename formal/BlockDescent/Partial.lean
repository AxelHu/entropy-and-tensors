import BlockDescent.Saving
import BlockDescent.Moment

/-! Eliminate every partial span while controlling the number of full-span misses. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {p q n k : ℕ} {F : Probe H A C} {S T : Submodule ℤ A}

abbrev Total (F : Probe H A C) := reach F ⊤

def Full (F : Probe H A C) (x : Fin n → A) (w : Fin k → Fin n → H) :=
  span ℤ (Set.range x) = ⊤ ∧ ∀ j, readRow F x (w j) = 0

lemma full_bound [Finite H] {R : ℕ} (e : Nat.card A^n = Nat.card (Total F)^k * R)
    (x : Fin n → A) :
    Nat.card {w : Fin k → Fin n → H // Full F x w} * Nat.card (Fin n → A) ≤
      Nat.card (Fin k → Fin n → H) * R := by
  by_cases hs : span ℤ (Set.range x) = ⊤
  · have eq : Full F x = (fun w : Fin k → Fin n → H => ∀ j, readRow F x (w j) = 0) :=
      funext fun _ => propext ⟨fun h => h.2,fun h => ⟨hs,h⟩⟩
    rw [eq,Nat.card_fun,Nat.card_fin,e,←mul_assoc]
    apply Nat.mul_le_mul_right
    have t := count_kernel (readRow F x) (a:=1) (m:=Nat.card (Total F)^k)
      (l:=k) (by rw [read_range,hs,one_mul])
    simpa only [mul_one] using t
  · haveI : IsEmpty {w : Fin k → Fin n → H // Full F x w} := ⟨fun w => hs w.property.1⟩
    simp

lemma span_event {x : Fin n → A} {w : Fin k → Fin n → H}
    (ne : x ≠ 0) (miss : act F w x = 0) :
    ∃ y : Fin n → span ℤ (Set.range x), Miss F _ y w := by
  have mem (i : Fin n) : x i ∈ span ℤ (Set.range x) :=
    Submodule.subset_span (Set.mem_range_self i)
  have nz : span ℤ (Set.range x) ≠ ⊥ := by
    intro h
    apply ne
    ext i
    simpa [h] using mem i
  exact ⟨fun i => ⟨x i,mem i⟩,nz,rfl,congrFun miss⟩

lemma find_partial [Finite A] [Finite H] {R : ℕ} (hr : 1 < R)
    (e : Nat.card A^n = Nat.card (Total F)^k * R)
    (proper : ∀ S : Submodule ℤ A, S ≠ ⊥ → S ≠ ⊤ →
      8 * Nat.card (Submodule ℤ A) * Nat.card S ^ n ≤ Nat.card (reach F S) ^ k) :
    ∃ w : Fin k → Fin n → H, (∀ x, x ≠ 0 → act F w x = 0 → Full F x w) ∧
      Nat.card {x // Full F x w} + 1 < 2*R := by
  let P (S : Submodule ℤ A) (x : Fin n → S) (w : Fin k → Fin n → H) :=
    S ≠ ⊤ ∧ Miss F S x w
  have rare (S : Submodule ℤ A) (x : Fin n → S) :
      Nat.card {w // P S x w} * (8 * Nat.card (Submodule ℤ A)) * Nat.card (Fin n → S) ≤
        Nat.card (Fin k → Fin n → H) := by
    by_cases hs : S ≠ ⊤
    · rw [show P S x = Miss F S x from funext (fun w => propext
        ⟨fun t => t.2,fun t => ⟨hs,t⟩⟩)]
      exact scarce x (fun ne => proper S ne hs)
    · haveI : IsEmpty {w // P S x w} := ⟨fun w => hs w.property.1⟩
      simp
  obtain ⟨w,hw,c⟩ := choose_partial hr (fun S : Submodule ℤ A => Fin n → S)
    P (Full F) rare (full_bound e)
  refine ⟨w,fun x ne h => ⟨?_,congrFun h⟩,c⟩
  obtain ⟨y,hy⟩ := span_event ne h
  exact by_contra fun he => hw _ y ⟨he,hy⟩

end
end BlockDescent
