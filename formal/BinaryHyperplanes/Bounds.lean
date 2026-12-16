import BinaryHyperplanes.Pairs

/-! Two-sided representation bounds under the intrinsic hypotheses. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]

variable [Fintype (Dual K W)] [Fintype V]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem total_zero (a b : W) (big : 4 ≤ finrank K W) :
    (∑ c : Dual K W, c a * c b) = 0 := by
  classical
  apply parity {a,b}
  · have h := card_insert_le a ({b} : Finset W)
    rw [card_singleton] at h
    omega
  · intro c d h
    rw [h a (by simp),h b (by simp)]

omit [FiniteDimensional K V] in
theorem with_basis (s : ∀ x y, B x y = B y x) (h : Regular B)
    (low : Thin B) (big : 4 ≤ finrank K W) (dim : finrank K V + 1 = finrank K W)
    (b : Basis ι K V) (nt : ∃ x : V, x ≠ 0) {e : W} (ne : e ≠ 0) :
    finrank K W ≤ 2 * reps B e + 2 ∧
    finrank K W + 1 + 2 * reps B e ≤ 2^finrank K W := by
  classical
  obtain ⟨P⟩ := parameters h dim
  let S := defects (table B b) e
  have size : #S = 2 * (reps B e + 1) := P.size s h low b nt dim ne
  have zero : (0 : Dual K W) ∈ S := by
    unfold S
    rw [mem_defects]
    exact (P.cover s b nt 0).mpr ⟨0,P.zero⟩
  have even : ∑ _ ∈ S, (1 : K) = 0 := by rw [sum_const,nsmul_eq_mul,size,Nat.cast_mul,
    show ((2:ℕ):K) = 0 from ZMod.natCast_self _,zero_mul,zero_mul]
  obtain ⟨z,nz,diag,g⟩ := intrinsic s h dim big b e even
  have cap := dimension_cap s low (by omega) z nz diag
  have a := cap (S.erase 0) (by
    intro x y
    have t := add_sum_erase S (fun c => c (B x x) * c (B y y)) zero
    simp only [LinearMap.zero_apply,zero_mul,zero_add] at t
    exact t.trans (g x y))
  have j := cap Sᶜ (by
    intro x y
    have t := sum_add_sum_compl S (fun c => c (B x x) * c (B y y))
    rw [total_zero _ _ big,g x y] at t
    exact add_left_cancel (t.trans (twice _).symm))
  rw [card_compl,card_dual] at j
  have sm : #S ≤ 2^finrank K W := by rw [← card_dual]; exact card_le_univ S
  have := card_erase_add_one zero
  omega

omit [Fintype (Dual K W)] [Fintype V] in
theorem intrinsic_bounds (s : ∀ x y, B x y = B y x) (h : Regular B)
    (low : Thin B) (big : 4 ≤ finrank K W) (dim : finrank K V + 1 = finrank K W)
    {e : W} (ne : e ≠ 0) :
    finrank K W ≤ 2 * reps B e + 2 ∧
    finrank K W + 1 + 2 * reps B e ≤ 2^finrank K W := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Dual K W) := Module.finite_of_finite K
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (Dual K W)
  haveI : Nontrivial V := (finrank_pos_iff (R:=K)).mp (by omega)
  exact with_basis s h low big dim (finBasis K V) (exists_ne 0) ne
end BinaryHyperplanes
