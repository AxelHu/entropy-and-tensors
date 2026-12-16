import ProductFlags.SetJump
import ProductFlags.VectorJump

/-! Admissible cost trajectories. The argument n stands for a prefix of size n+1. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

structure Schedule (d : ℕ → ℕ) : Prop where
  space (n : ℕ) : n + 1 ≤ d n
  jump (n : ℕ) : d n ≠ d (n+1) → 2 * (n+1) ≤ d (n+1)

theorem Schedule.late {d : ℕ → ℕ} (h : Schedule d) (N : ℕ) :
    ∃ n ≥ N, 2*n ≤ d n := by
  by_contra! bad
  have hc (i : ℕ) : d (N+i) = d N := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc]
      have : d (N+i) = d (N+i+1) := by
        by_contra e
        exact (bad _ (by omega)).not_ge (h.jump _ e)
      exact this.symm.trans ih
  have h₁ := h.space (N+d N)
  rw [hc] at h₁
  omega

open scoped Pointwise
theorem group_schedule {G : Type*} [Group G] [DecidableEq G]
    (A B : ℕ → Finset G) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n, #(A n) = n) (bb : ∀ n, #(B n) = n) :
    Schedule (fun n => #(A (n+1) * B (n+1))) := by
  constructor
  · intro n
    obtain ⟨b,h⟩ := card_pos.mp (show 0 < #(B (n+1)) by rw [bb]; omega)
    have e : (A (n+1)).image (fun a => a * b) ⊆ A (n+1) * B (n+1) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact mem_mul.mpr ⟨t,ht,b,h,rfl⟩
    have := card_le_card e
    rwa [card_image_of_injective _ (show Function.Injective (fun a => a*b)
      from fun _ _ => mul_right_cancel),aa] at this
  · intro n h
    have e := group_jump (ha (Nat.le_succ (n+1))) (hb (Nat.le_succ (n+1)))
      (fun e => h (congrArg Finset.card e))
    rwa [aa,bb,← two_mul] at e

open Module
theorem linear_schedule {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (A B : ℕ → Submodule K D) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n, finrank K (A n) = n) (bb : ∀ n, finrank K (B n) = n) :
    Schedule (fun n => finrank K ↥(A (n+1) * B (n+1))) := by
  have fa (n : ℕ) := Module.finite_of_finrank_pos (show 0 < finrank K (A (n+1))
    by rw [aa]; omega)
  have fb (n : ℕ) := Module.finite_of_finrank_pos (show 0 < finrank K (B (n+1))
    by rw [bb]; omega)
  constructor
  · intro n
    haveI := fa n
    haveI := fb n
    haveI := product_finite (A (n+1)) (B (n+1))
    obtain ⟨b,h,hn⟩ : ∃ b ∈ B (n+1), b ≠ 0 := by
      by_contra! h
      have e : B (n+1) = ⊥ := le_bot_iff.mp fun b e => (Submodule.mem_bot K).mpr (h b e)
      have h₀ := Submodule.finrank_eq_zero.mpr e
      rw [bb] at h₀
      omega
    let R := LinearMap.mulRight K b
    have e : (A (n+1)).map R ≤ A (n+1) * B (n+1) := by
      rintro _ ⟨t,ht,rfl⟩
      exact Submodule.mul_mem_mul ht h
    have := Submodule.finrank_mono e
    rwa [image_rank R (fun _ _ => mul_right_cancel₀ hn),aa] at this
  · intro n h
    haveI := fa (n+1)
    haveI := fb (n+1)
    have e := vector_jump (ha (Nat.le_succ (n+1))) (hb (Nat.le_succ (n+1)))
      (fun e => h (by rw [e]))
    rwa [aa,bb,← two_mul] at e

end ProductFlags
