import FourCopies.Dominance
import FourCopies.Layout

/-! A single regular-module probe and coprime cancellation. -/
namespace FourCopies
open Finset

variable {R : Type*} [Ring R] [StarRing R]
variable {I : Type*} [Fintype I] [DecidableEq I]

def bar (v : I → R) : Matrix I Unit R := Matrix.of fun i _ => v i

def shake (x : Matrix I I R) (v : I → R) := fun i => (x * bar v) i ()

omit [StarRing R] [DecidableEq I] in
theorem bar_shake (x : Matrix I I R) (v : I → R) :
    bar (shake x v) = x * bar v := by ext; rfl

omit [StarRing R] in
theorem shake_inv {x y : Matrix I I R} (h : x*y=1) (v : I → R) :
    shake x (shake y v) = v := by
  ext i
  change (x * bar (shake y v)) i () = _
  rw [bar_shake,← Matrix.mul_assoc,h,Matrix.one_mul]
  rfl

theorem diag_eval (a : R) (v : I → R) :
    (Matrix.conjTranspose (bar v) * Matrix.scalar I a * bar v) () () =
        ∑ i, weight a (v i) := by
  simp [weight,bar,Matrix.mul_apply,Matrix.diagonal_apply]

omit [StarRing R] [Fintype I] in
theorem char_sum (c : AddChar R ℂ) (x : I → R) (s : Finset I) :
    c (∑ i ∈ s, x i) = ∏ i ∈ s, c (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

variable [Fintype R]

theorem repeat_freq (a : R) (c : AddChar R ℂ) :
    freq (fun v : I → R => ∑ i, weight a (v i)) c =
        freq (weight a) c ^ Fintype.card I := by
  calc
    _ = ∑ v : I → R, ∏ i, c (weight a (v i)) := by
      unfold freq
      exact sum_congr rfl fun v _ => char_sum c _ _
    _ = _ := by
      rw [← Fintype.prod_sum (κ:=fun _ : I => R) (fun (_ : I) (x : R) => c (weight a x))]
      simp [freq]

theorem powered_freq {e : R} (u : IsUnit e) {n : ℕ} (h : Works e n) (c : AddChar R ℂ) :
    freq (weight e) c ^ n = freq (weight 1) c ^ n := by
  obtain ⟨x,hx⟩ := h
  have a := u.map (Matrix.scalar (Fin n))
  rw [← hx] at a
  obtain ⟨y,hy⟩ := (isUnit_of_mul_isUnit_right a).exists_left_inv
  let w : (Fin n → R) ≃ (Fin n → R) :=
    ⟨shake x,shake y,shake_inv hy,shake_inv (mul_eq_one_comm.mp hy)⟩
  have d (v : Fin n → R) :
      (∑ i, weight e (v i)) = ∑ i, weight 1 (w v i) := by
    change _ = ∑ i, weight 1 (shake x v i)
    rw [← diag_eval,← diag_eval,bar_shake,← hx,map_one,Matrix.conjTranspose_mul,
      ← Matrix.star_eq_conjTranspose x]
    simp only [Matrix.mul_assoc]
  have p := freq_equiv (q:=fun v : Fin n → R => ∑ i, weight e (v i))
    (r:=fun v : Fin n → R => ∑ i, weight 1 (v i)) w d c
  simpa only [repeat_freq,Fintype.card_fin] using p

end FourCopies
