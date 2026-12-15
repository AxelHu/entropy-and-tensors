import PricedCover.Scalar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Unnormalized bias counts. Orthogonality works equally well by
contracting the scalar tensor in one slot or in the coefficient vector. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable [NeZero p] {X : Type} [AddCommGroup X] [Fintype X]

open scoped Classical in
lemma character_sum (f : X → Cyc p m) (h : ∀ x y, f (x+y) = f x + f y) :
    (∑ x, ZMod.stdAddChar (f x)) =
      if ∀ x, f x = 0 then (Fintype.card X:ℂ) else 0 := by
  classical
  split
  · rename_i z; simp [z,AddChar.map_zero_eq_one]
  rename_i nz
  push Not at nz
  obtain ⟨x,hx⟩ := nz
  have diff : ZMod.stdAddChar (f x) ≠ 1 := by
    intro e
    apply hx
    apply ZMod.injective_stdAddChar
    rw [e,AddChar.map_zero_eq_one]
  have sh := Fintype.sum_equiv (Equiv.addLeft x)
    (fun y => ZMod.stdAddChar (f (x+y))) (fun y => ZMod.stdAddChar (f y))
    (fun _ => rfl)
  simp only [h,AddChar.map_add_eq_mul,←mul_sum] at sh
  exact (mul_eq_zero.mp (show (ZMod.stdAddChar (f x) - 1) *
    (∑ y, ZMod.stdAddChar (f y)) = 0 by rw [sub_mul,one_mul,sh,sub_self])).resolve_left
    (sub_ne_zero.mpr diff)

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

open scoped Classical in
def quiet (i : I) (T : Data p m I V → Cyc p m) :=
  univ.filter fun x => ∀ v, T (update x i v) = 0

lemma bias_count (i : I) (T : Data p m I V → Cyc p m) (h : DataMulti T) :
    (∑ x, ZMod.stdAddChar (T x)) = ((quiet i T).card:ℂ) := by
  classical
  let A := V → Cyc p m
  let Ψ := ZMod.stdAddChar (N:=p^m)
  have shift (v : A) : (∑ x, Ψ (T (update x i (x i + v)))) = ∑ x, Ψ (T x) := by
    let u : Data p m I V := update 0 i v
    apply Fintype.sum_equiv (Equiv.addRight u)
    intro x
    have e : update x i (x i + v) = x + u := by
      funext j
      by_cases a : j = i
      · subst j; simp [u]
      simp [u,a,update_of_ne]
    exact congrArg (fun y => Ψ (T y)) e
  have inner (x : Data p m I V) :
      (∑ v : A, Ψ (T (update x i (x i + v)))) =
      if ∀ v, T (update x i v) = 0 then (Fintype.card A : ℂ) else 0 := by
    apply Eq.trans _ (character_sum (fun v => T (update x i v)) (h x i))
    exact Fintype.sum_equiv (Equiv.addLeft (x i)) _ _ (fun _ => rfl)
  have e : ∑ v : A, ∑ x, Ψ (T (update x i (x i + v))) =
      (Fintype.card A:ℂ) * (∑ x, Ψ (T x)) := by
    simp_rw [shift];rw [sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm] at e
  simp_rw [inner] at e
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm] at e
  have z : (Fintype.card A:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=A)).ne'
  exact (mul_left_cancel₀ z e).symm

open scoped Classical in
def silence (p m : ℕ) [NeZero p] (c : (I → V) → ℕ) :=
  (univ : Finset (Data p m I V)).filter fun x => ∀ z, tensor c x z = 0

omit [NeZero p] [DecidableEq V] in
lemma fixed_multi (c : (I → V) → ℕ) (z : Tags p m I V) : DataMulti (fixed c z) :=
  fun x i u v => (tensor_multi c).input x i u v z

lemma average_character (i : I) (c : (I → V) → ℕ) :
    ∑ z : Tags p m I V, (quiet i (fixed c z)).card =
      (silence p m c).card * Fintype.card (Tags p m I V) := by
  classical
  have e : ∑ z : Tags p m I V, ((quiet i (fixed c z)).card : ℂ) =
      ((silence p m c).card:ℂ) * Fintype.card (Tags p m I V) := by
    simp_rw [←bias_count i _ (fixed_multi _ _)]
    rw [sum_comm]
    unfold fixed
    simp_rw [character_sum _ ((tensor_multi c).tag _)]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  exact_mod_cast e

end
end PricedCover
