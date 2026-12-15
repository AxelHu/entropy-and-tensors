import PricedCover.Moment

/-! Exponential concentration around the exact first moment. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical

def sqerr (a b : ℕ) := ((a-b) + (b-a))^2

lemma sqerr_id (a b : ℕ) : sqerr a b + 2*b*a = a^2 + b^2 := by
  rcases le_total a b with h|h
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    unfold sqerr;rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (by omega)];ring
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold sqerr;rw [Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (by omega)];ring

lemma deviations {X : Type} [Fintype X] (f : X → ℕ) (a b : ℕ)
    (h : ∑ x, f x = a * Fintype.card X)
    (q : ∑ x, (f x)^2 = (b + a^2) * Fintype.card X) :
    ∑ x, sqerr (f x) a = b * Fintype.card X := by
  have e := sum_congr (s₁:=univ) rfl (fun x _ => sqerr_id (f x) a)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,q,h,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id] at e
  apply Nat.add_right_cancel (m:=2*a*(a*Fintype.card X))
  rw [e];ring

variable [NeZero p] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (c : (I → V) → ℕ)

lemma centered (i : I) :
    ∑ z : Tags p m I V, sqerr (quiet i (fixed c z)).card (silence p m c).card =
      collisions univ (tensor (p:=p) (m:=m) c) * Fintype.card (Tags p m I V) :=
  deviations _ _ _ (average_character i c) (second_moment c i)

def residue (p m : ℕ) (I V : Type) [NeZero p] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] :=
  Fintype.card (Labels m I V)^2 * Fintype.card (Data p m I V)

theorem variance {Q : ℕ} [NeZero Q] (i : I) (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (hk : 2 ≤ Fintype.card I) {r : ℕ} (hr : ∀ b, AddCover c b → r ≤ cost b) :
    (∑ z : Tags p m I (V × Fin Q),
      sqerr (quiet i (fixed (blow Q c) z)).card (silence p m (blow Q c)).card) *
        p^(Q*(2*r + (Fintype.card I - 2))) ≤
      Fintype.card (Tags p m I (V × Fin Q)) *
        (residue p m I V * Fintype.card (Point p m Q I V)^2) := by
  rw [centered, mul_comm (collisions _ _),mul_assoc,residue,mul_assoc]
  exact Nat.mul_le_mul_left _ (thin_collisions (Q:=Q) (p:=p) c hp hc hk hr)

end
end PricedCover
