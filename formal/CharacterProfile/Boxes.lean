import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith

/-! Uniformly separate a finite list of errors by a logarithmic number
of characters. One color class per factor avoids these errors in triple differences. -/
noncomputable section
namespace CharacterProfile
open Finset
open scoped Classical

lemma cover :
    ∃ Q : ℕ, 0 < Q ∧ ∃ f : Circle → Fin Q, ∀ x y : Circle, f x = f y →
      ‖(x:ℂ) - (y:ℂ)‖ < 1 / 6 := by
  obtain ⟨S,_,hf,he⟩ := (isCompact_sphere (0:ℂ) 1).finite_cover_balls
    (show 0 < (1:ℝ) / 12 by norm_num)
  letI := hf.fintype
  choose g hg using fun x : Circle => show ∃ z : S, dist (x:ℂ) z.val < 1 / 12 from by
    obtain ⟨z,mz⟩ := Set.mem_iUnion.mp (he x.property)
    obtain ⟨hz,mem⟩ := Set.mem_iUnion.mp mz
    exact ⟨⟨z,hz⟩,mem⟩
  letI : Nonempty S := ⟨g 1⟩
  refine ⟨Fintype.card S,Fintype.card_pos,Fintype.equivFin S ∘ g,fun x y eq => ?_⟩
  rw [← dist_eq_norm]
  have same := (Fintype.equivFin S).injective eq
  have a := hg x
  rw [same] at a
  linarith [dist_triangle_right (x:ℂ) (y:ℂ) (g y).val,hg y]

variable {A : Type*} [AddCommGroup A] [Finite A]

lemma cut (S : Finset A) (nz : 0 ∉ S) :
    ∃ ψ : AddChar A ℂ, 3 * (S.filter (fun a => 1 / 2 < (ψ a).re)).card ≤ 2 * S.card := by
  have each (a : A) (ha : a ∈ S) : ∑ ψ : AddChar A ℂ, (ψ a).re = 0 := by
    have z : a ≠ 0 := by rintro rfl;exact nz ha
    rw [← Complex.re_sum,AddChar.sum_apply_eq_zero_iff_ne_zero.mpr z]
    rfl
  have total : ∑ ψ : AddChar A ℂ, (∑ a ∈ S, (ψ a).re) ≤ ∑ _ : AddChar A ℂ, (0:ℝ) := by
    rw [sum_comm,sum_eq_zero each,sum_const_zero]
  obtain ⟨ψ,_,good⟩ := exists_le_of_sum_le univ_nonempty total
  refine ⟨ψ,?_⟩
  have e (a : A) (_ : a ∈ S) :
      (if 1 / 2 < (ψ a).re then (3:ℝ) else 0) ≤ 2 + 2 * (ψ a).re := by
    have t := neg_le_abs (ψ a).re
    have w := (Complex.abs_re_le_norm (ψ a)).trans_eq (ψ.norm_apply a)
    split <;> linarith
  have bd := sum_le_sum e
  rw [← sum_filter,sum_const,sum_add_distrib,sum_const,← mul_sum,nsmul_eq_mul,nsmul_eq_mul] at bd
  have h : (3:ℝ) * (S.filter (fun a => 1 / 2 < (ψ a).re)).card ≤ 2 * S.card := by linarith
  exact_mod_cast h

lemma short (ψ : AddChar A ℂ) (x y : A) : ‖ψ (x-y) - 1‖ = ‖ψ x - ψ y‖ := by
  rw [ψ.map_sub_eq_div]
  have nz : ψ y ≠ 0 := by
    intro e; have h := ψ.norm_apply y; rw [e,norm_zero] at h; exact zero_ne_one h
  rw [div_sub_one nz,norm_div,ψ.norm_apply,div_one]

lemma near (ψ : AddChar A ℂ) (a b : A) :
    ‖ψ (a+b) - 1‖ ≤ ‖ψ a - 1‖ + ‖ψ b - 1‖ := by
  rw [ψ.map_add_eq_mul,show ψ a * ψ b - 1 = (ψ a - 1)*ψ b + (ψ b - 1) by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,ψ.norm_apply,mul_one]

theorem boxes {Q : ℕ} (f : Circle → Fin Q)
    (close : ∀ x y : Circle, f x = f y → ‖(x:ℂ) - (y:ℂ)‖ < 1 / 6)
    (j : ℕ) (S : Finset A) (nz : 0 ∉ S) (budget : 2^j * S.card < 3^j) :
    ∃ F : A → Fin (Q^j), ∀ a b c d u v,
      F a = F b → F c = F d → F u = F v → (a-b)+(c-d)+(u-v) ∉ S := by
  induction j generalizing S with
  | zero =>
    simp only [pow_zero,one_mul,Nat.lt_one_iff,card_eq_zero] at budget
    exact ⟨fun _ => ⟨0,by simp⟩,by simp [budget]⟩
  | succ j ih =>
    obtain ⟨ψ,hψ⟩ := cut S nz
    let T := S.filter (fun a => 1 / 2 < (ψ a).re)
    have tb : 2^j * T.card < 3^j := by
      rw [pow_succ,pow_succ] at budget
      change 3 * T.card ≤ _ at hψ
      apply lt_of_mul_lt_mul_left _ (by norm_num : 0 ≤ (3:ℕ))
      nlinarith [Nat.mul_le_mul_left (2^j) hψ]
    obtain ⟨g,hg⟩ := ih T (fun h => nz (mem_filter.mp h).1) tb
    let φ : A → Circle := fun x => ⟨ψ x,mem_sphere_zero_iff_norm.mpr (ψ.norm_apply x)⟩
    rw [pow_succ]
    refine ⟨fun x => finProdFinEquiv (g x,f (φ x)),?_⟩
    intro a b c d u v ab cd uv mem
    obtain ⟨h₁,e₁⟩ := Prod.mk.inj (finProdFinEquiv.injective ab)
    obtain ⟨h₂,e₂⟩ := Prod.mk.inj (finProdFinEquiv.injective cd)
    obtain ⟨h₃,e₃⟩ := Prod.mk.inj (finProdFinEquiv.injective uv)
    apply hg _ _ _ _ _ _ h₁ h₂ h₃
    refine mem_filter.mpr ⟨mem,?_⟩
    have e (x y : A) (h : f (φ x) = f (φ y)) : ‖ψ (x-y) - 1‖ < 1 / 6 :=
      (short ψ x y).trans_lt (close _ _ h)
    have z := neg_le_abs (ψ ((a-b)+(c-d)+(u-v)) - 1).re
    have w := Complex.abs_re_le_norm (ψ ((a-b)+(c-d)+(u-v)) - 1)
    rw [Complex.sub_re,Complex.one_re] at z w
    linarith [e a b e₁,e c d e₂,e u v e₃,near ψ (a-b) (c-d), near ψ ((a-b)+(c-d)) (u-v)]

end CharacterProfile
