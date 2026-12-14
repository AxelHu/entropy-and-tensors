import FourCopies.Spectrum

/-! Radical orthogonality and cancellation with a dominated catalyst. -/
namespace FourCopies
open Finset
variable {A X Y Z : Type*} [AddCommGroup A] [AddCommGroup X] [Fintype X]

omit [Fintype X] in
theorem zero_diff {q : X → A} (h : Quad q) (z : X) :
    diff q z 0 = 0 := by
  have a := h z 0 0
  rw [zero_add] at a
  exact add_left_cancel ((add_zero _).trans a).symm

open scoped Classical in
theorem row {q : X → A} (h : Quad q) (c : AddChar A ℂ) (z : X) :
    ∑ x, c (diff q z x) = if Rad q c z then (Fintype.card X:ℂ) else 0 := by
  classical
  let ψ : AddChar X ℂ :=
    ⟨fun x => c (diff q z x),by dsimp; rw [zero_diff h,AddChar.map_zero_eq_one],
      by intro x y; dsimp; rw [h,AddChar.map_add_eq_mul]⟩
  have s : ψ=0 ↔ Rad q c z := by
    constructor
    · intro p x
      change ψ x = 1
      rw [p]
      rfl
    · intro p
      ext x
      exact p x
  change ∑ x, ψ x = _
  rw [AddChar.sum_eq_ite,if_congr s rfl rfl]

theorem magnitude {q : X → A} (h : Quad q) {c : AddChar A ℂ}
    [DecidablePred (Rad q c)] (v : Silent q c) :
    freq q c * freq (fun x => -q x) c =
       ((univ.filter (Rad q c)).card:ℂ)*Fintype.card X := by
  classical
  have shifted (x : X) : freq q c = ∑ z, c (q (z+x)) :=
    (Equiv.sum_comp (Equiv.addRight x) (fun z => c (q z))).symm
  calc
    _ = ∑ x, ∑ z, c (q z)*c (diff q z x) := by
      rw [show freq (fun x => -q x) c = ∑ x,c (-q x) from rfl,mul_sum]
      refine sum_congr rfl ?_
      intro x _
      rw [shifted x,sum_mul]
      refine sum_congr rfl ?_
      intro z _
      rw [expand q c z x,mul_assoc,← AddChar.map_add_eq_mul c (q x) (-q x),add_neg_cancel,
        AddChar.map_zero_eq_one,mul_one]
    _ = ∑ z, if Rad q c z then (Fintype.card X:ℂ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro z _
      rw [← mul_sum,row h c z]
      by_cases hz : Rad q c z
      · simp [hz,v z hz]
      · simp [hz]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem support {q : X → A} (h : Quad q) (c : AddChar A ℂ) :
    freq q c ≠ 0 ↔ Silent q c := by
  classical
  refine ⟨silent_of_nonzero,?_⟩
  intro v hz
  have z : Rad q c 0 := by
    intro x
    have s : diff q 0 x = diff q x 0 := by unfold diff; simp
    rw [s,zero_diff h,AddChar.map_zero_eq_one]
  have good : (univ.filter (Rad q c)).card ≠ 0 :=
    card_ne_zero.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  have e := magnitude h v
  rw [hz,zero_mul] at e
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr good)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) e.symm

variable [Fintype Y] [Fintype Z]

theorem cancel_probe [Finite A] (s : X → A) (q : Y → A) (r : Z → A)
    (h : Quad s)
    (left : ∀ c, freq q c ≠ 0 → Silent s c)
    (right : ∀ c, freq r c ≠ 0 → Silent s c)
    (e : X × Y ≃ X × Z)
    (same : ∀ v, s v.1 + q v.2 = s (e v).1 + r (e v).2)
    (y : Y) : ∃ z, r z = q y := by
  refine detect (fun c => ?_) y
  have eq := freq_equiv (q:=fun t : X × Y => s t.1 + q t.2)
    (r:=fun t : X × Z => s t.1 + r t.2) e same c
  rw [freq_sum,freq_sum] at eq
  by_cases hs : Silent s c
  · exact mul_left_cancel₀ ((support h c).mpr hs) eq
  · exact (not_ne_iff.mp (mt (left c) hs)).trans (not_ne_iff.mp (mt (right c) hs)).symm

end FourCopies
