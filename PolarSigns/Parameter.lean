import PolarSigns.Block

/-! The additive data retained before reducing a matrix polarization. -/
namespace PolarSigns
open Matrix
variable {R S : Type*} [Ring R] [Ring S] [StarRing R] [StarRing S]

def face (π : R →+* S) (b : S) := ∃ a : R, Balanced a ∧ π a = b
def tangent (π : R →+* S) (b : S) := ∃ a : R, a + star a = 0 ∧ π a = b

omit [StarRing S] in
theorem face_coset {π : R →+* S} {t : R} (h : Balanced t) (b : S) :
    face π b ↔ tangent π (b - π t) := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a-t,?_,map_sub π a t⟩
    rw [star_sub,star_eq h,star_eq ha]
    abel
  · rintro ⟨a,ha,hb⟩
    refine ⟨a+t,?_,by rw [map_add,hb,sub_add_cancel]⟩
    unfold Balanced
    rw [star_add,add_add_add_comm,ha,zero_add]; exact h

theorem tangent_min (π : R →+* S) (hs : Function.Surjective π)
    (st : ∀ x, π (star x) = star (π x)) (b : S) : tangent π (b - star b) := by
  obtain ⟨a,rfl⟩ := hs b
  exact ⟨a - star a,by rw [star_sub,star_star]; abel,by rw [map_sub,st]⟩

theorem tangent_conj (π : R →+* S) (hs : Function.Surjective π)
    (st : ∀ x, π (star x) = star (π x)) {b : S} (h : tangent π b) (c : S) :
    tangent π (star c * b * c) := by
  obtain ⟨d,rfl⟩ := hs c
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨star d * a * d,?_,by simp only [map_mul,st]⟩
  rw [StarMul.star_mul,StarMul.star_mul,star_star,← mul_assoc,← add_mul,← mul_add,ha,mul_zero,zero_mul]

theorem bal_iff {n : Type*} [LinearOrder n] [Fintype n] (m : Matrix n n R) :
    Balanced m ↔ ∀ i j, m i j + star (m j i) = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    have H := congrArg (fun x : Matrix n n R => x i j) h
    simpa only [Matrix.add_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Matrix.one_apply] using H
  · intro h; unfold Balanced; ext i j
    simpa only [Matrix.add_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Matrix.one_apply] using h i j

theorem matrix_face {n : Type*} [LinearOrder n] [Fintype n] (π : R →+* S)
    (hs : Function.Surjective π) (st : ∀ x, π (star x) = star (π x))
    (b : Matrix n n S) :
    (∃ a : Matrix n n R, Balanced a ∧ ∀ i j, π (a i j) = b i j) ↔
      Balanced b ∧ (∀ i, face π (b i i)) := by
  constructor
  · rintro ⟨a,h,hb⟩
    refine ⟨(bal_iff _).mpr fun i j => ?_,fun i => ⟨_,corner h i,hb i i⟩⟩
    simpa only [map_add,st,hb,apply_ite π,map_one,map_zero] using
      congrArg π ((bal_iff a).mp h i j)
  · rintro ⟨hb,h⟩
    choose d hd pd using h
    choose v hv using hs
    let a : Matrix n n R := of fun i j =>
      if i = j then d i else if i < j then v (b i j) else -star (v (b j i))
    refine ⟨a,(bal_iff _).mpr ?_,?_⟩
    · intro i j
      rcases lt_trichotomy i j with lt | eq | gt
      · simp [a,lt,lt.ne,lt.ne',not_lt.mpr lt.le]
      · subst j; simpa [a] using hd i
      · simp [a,gt,gt.ne,gt.ne',not_lt.mpr gt.le]
    · intro i j
      rcases lt_trichotomy i j with lt | eq | gt
      · simp [a,lt,lt.ne,hv]
      · subst j; simp [a,pd]
      · have H := (bal_iff _).mp hb i j
        rw [if_neg gt.ne'] at H
        simpa [a,gt.ne',not_lt.mpr gt.le,st,hv] using
          (eq_neg_of_add_eq_zero_left H).symm

end PolarSigns
