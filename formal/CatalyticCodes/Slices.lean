import CatalyticCodes.Fourier

/-!
The triple cut of an odd-cycle tensor recovers a diagonal algebra.
`isolate` gives its individual slices by inverting the exterior labels.
`diagonal` is the intrinsic characterization at the left endpoint.
-/
namespace CatalyticCodes
open Finset
open scoped Classical
noncomputable section
variable {A : Type*} [AddCommGroup A] [Fintype A]
variable (K : A ≃+ AddChar A ℂ)

def corner (u : A → A → ℂ) (a b c : A) := u a c * K (a+c) b

def external (p q a b c : A) := K p a * K q c * K (a+c) b

theorem row (d a : A) :
    ∑ p : A, K p (-d) * K p a =
      if a = d then (Fintype.card A : ℂ) else 0 := by
  simp_rw [← AddChar.map_add_eq_mul]
  change (∑ p : A, K.toEquiv p (-d+a)) = _
  rw [Equiv.sum_comp K.toEquiv (fun χ : AddChar A ℂ => χ (-d+a))]
  rw [AddChar.sum_apply_eq_ite]
  simp [add_comm,← sub_eq_add_neg,sub_eq_zero]

theorem isolate (d e a b c : A) :
    ∑ p : A, ∑ q : A, K p (-d) * K q (-e) * external K p q a b c =
      (Fintype.card A : ℂ)^2 *
        corner K (fun x z => if x = d ∧ z = e then 1 else 0) a b c := by
  have h (p q : A) : K p (-d) * K q (-e) * external K p q a b c =
      K p (-d) * K p a * (K q (-e) * K q c) * K (a+c) b := by
    unfold external; ring
  simp_rw [h,← sum_mul,← mul_sum,← sum_mul,row]
  by_cases ha : a = d <;> by_cases hc : c = e <;> simp [corner,ha,hc,pow_two]

def preserves (M : A → A → ℂ) :=
  ∀ u : A → A → ℂ, ∃ v : A → A → ℂ,
    ∀ a b c, ∑ d : A, M a d * corner K u d b c = corner K v a b c

theorem diagonal (M : A → A → ℂ) :
    preserves K M ↔ ∀ a d, a ≠ d → M a d = 0 := by
  constructor
  · intro h a d hd
    obtain ⟨v,hv⟩ := h (fun x z => if x = d ∧ z = 0 then 1 else 0)
    have eq (b : A) : M a d * K d b = v a 0 * K a b := by
      simpa [corner, mul_ite, ite_mul] using hv a b 0
    have eq0 : M a d = v a 0 := by simpa using eq 0
    by_contra ne
    apply hd
    apply K.injective
    ext b
    apply mul_left_cancel₀ ne
    rw [eq b,eq0]
  · intro h u
    refine ⟨fun a c => M a a * u a c,fun a b c => ?_⟩
    rw [sum_eq_single a]
    · simp [corner,mul_assoc]
    · intro z _ hz; rw [h a z (Ne.symm hz),zero_mul]
    · simp
end
end CatalyticCodes
