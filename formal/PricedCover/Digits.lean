import PricedCover.Triangular

/-! Counting independent tags seen only up to a different precision in each row. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [NeZero p]

def up {t : ℕ} (m : ℕ) (x : Cyc p t) : Cyc p m :=
  p^(m-t) • ((x.val:ℤ) : Cyc p m)

lemma up_eq {t : ℕ} (ht : t ≤ m) (x : ℤ) :
    up m (x : Cyc p t) = p^(m-t) • (x : Cyc p m) := by
  let y := (((x : Cyc p t)).val : ℤ)
  have h : dv p t (y-x) := by
    rw [←dv.cast,Int.cast_sub,dv.uncast,sub_self]
  have e := h.scale (m-t)
  rw [Nat.sub_add_cancel ht, ←dv.cast,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_sub,←Nat.cast_pow, ←nsmul_eq_mul,smul_sub,sub_eq_zero] at e
  exact e

lemma up_inj (hp : p.Prime) {t : ℕ} (ht : t ≤ m) :
    Injective (up (p:=p) (t:=t) m) := by
  intro x y h
  unfold up at h
  rw [←sub_eq_zero,←smul_sub,←Int.cast_sub,nsmul_eq_mul,Nat.cast_pow,
    ←Int.cast_natCast,←Int.cast_pow,←Int.cast_mul,dv.cast] at h
  have e := h.drop hp (Nat.sub_add_cancel ht).le
  rw [←dv.cast,Int.cast_sub,dv.uncast,dv.uncast,sub_eq_zero] at e
  exact e

lemma up_range (hp : p.Prime) {t : ℕ} (ht : t ≤ m) (x : Cyc p m) (h : p^t • x = 0) :
    ∃ y : Cyc p t, up m y = x := by
  have a : dv p m ((p:ℤ)^t * (x.val:ℤ)) := by
    rw [←dv.cast,Int.cast_mul,dv.uncast,Int.cast_pow,Int.cast_natCast,←Nat.cast_pow,
      ←nsmul_eq_mul]
    exact h
  obtain ⟨y,hy⟩ := (a.drop hp (Nat.add_sub_of_le ht).le).split
  refine ⟨(y:Cyc p t),?_⟩
  rw [up_eq ht,nsmul_eq_mul,Nat.cast_pow,←Int.cast_natCast,←Int.cast_pow,
    ←Int.cast_mul,←hy,dv.uncast]

def liftDigits (m : ℕ) {a : V → ℕ} (x : Digits p a) : V → Cyc p m := fun v => up m (x v)

lemma lift_injective (hp : p.Prime) {a : V → ℕ} (ha : ∀ v, a v ≤ m) :
    Injective (liftDigits (p:=p) (a:=a) m) := by
  intro x y e
  exact funext fun v => up_inj hp (ha v) (congrFun e v)

variable [Fintype V]

lemma count_tags (hp : p.Prime) (c t : V → ℕ)
    (hc : ∀ v, c v ≤ m) (ht : ∀ v, t v ≤ c v)
    {Q : Type} [Finite Q] (q : Digits p c → Q)
    (f : Digits p c → (V → Cyc p m)) (inj : Injective f)
    (cut : ∀ x y, q x = q y → ∀ v, p^(t v) • (f x v - f y v) = 0) :
    p^(∑ v, (c v - t v)) ≤ Nat.card Q := by
  classical
  let rep : Q → Digits p c := fun u =>
    if h : ∃ x, q x = u then h.choose else 0
  have right (x : Digits p c) : q x = q (rep (q x)) := by
    have ex : ∃ y, q y = q x := ⟨x,rfl⟩
    unfold rep;rw [dif_pos ex];exact ex.choose_spec.symm
  have aux (x : Digits p c) (v : V) :=
    up_range hp ((ht v).trans (hc v)) _ (cut x _ (right x) v)
  choose rem hr using aux
  let g := fun x => (q x,rem x)
  have gi : Injective g := by
    intro x y e
    obtain ⟨u,w⟩ := Prod.mk.inj e
    apply inj
    funext v
    have a := hr x v
    rw [w,u,hr] at a
    exact (sub_left_inj.mp a).symm
  have r := Nat.card_le_card_of_injective g gi
  rw [Nat.card_prod,digits_size,digits_size] at r
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos (∑ v, t v))
  rw [←pow_add,←sum_add_distrib]
  simp only [Nat.sub_add_cancel (ht _)]
  exact r

end
end PricedCover
