import DigitTPP.Encode

/-! The exact cyclic carry relation, avoiding any estimate on a discrete logarithm. -/
noncomputable section
namespace DigitTPP
variable {B r : ℕ} [NeZero r]

def jump (r : ℕ) : Cyc r := Multiplicative.ofAdd (1 : ZMod r)

lemma pred_pos (s : Cyc r) :
    ( (jump r)⁻¹ * s).toAdd.val + 1 = if s = 1 then r else s.toAdd.val := by
  let n := ((jump r)⁻¹ * s).toAdd.val
  have e : (((n+1 : ℕ) : ZMod r)) = s.toAdd := by
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    change -1 + s.toAdd + 1 = s.toAdd
    simp [add_right_comm]
  have lt : n < r := ZMod.val_lt _
  have one : s.toAdd.val = 0 ↔ s = 1 := by
    refine ⟨fun eq => ?_, ?_⟩
    · exact (show s.toAdd = 0 from ZMod.val_injective _ (by simpa using eq))
    · rintro rfl; exact ZMod.val_zero
  by_cases a : n+1 < r
  · have b := (congrArg ZMod.val e).symm.trans (ZMod.val_natCast_of_lt a)
    have c : s ≠ 1 := fun h => by have := one.mpr h; omega
    rw [if_neg c]
    exact b.symm
  · have a' : n+1 = r := by omega
    rw [a',ZMod.natCast_self] at e
    rw [if_pos (show s = 1 from (show s.toAdd = 0 from e.symm))]
    exact a'

lemma cycle_factor (h : 1 < B) (s : Cyc r) :
    (B:ℤ) * (B:ℤ)^((jump r)⁻¹*s).toAdd.val =
      (B:ℤ)^s.toAdd.val + if s = 1 then (width B r : ℤ) else 0 := by
  rw [← pow_succ', pred_pos]
  split
  · next e =>
    subst s
    rw [show (1:Cyc r).toAdd = 0 from rfl,ZMod.val_zero,pow_zero,width_cast h]
    ring
  · simp

lemma cycle_eval (h : 1 < B) (x : Cyc r → ℤ) (t : Cyc r) :
    (B:ℤ) * eval B (fun s => x ((t*jump r)*s)) =
      eval B (fun s => x (t*s)) + (width B r:ℤ) * x t := by
  have e : eval B (fun s => x ((t*jump r)*s)) =
      ∑ s : Cyc r, (B:ℤ)^((jump r)⁻¹*s).toAdd.val * x (t*s) :=
    Fintype.sum_equiv (Equiv.mulLeft (jump r)) _ _ (by intro s; simp [mul_assoc])
  rw [e,Finset.mul_sum]
  simp_rw [← mul_assoc,cycle_factor h,add_mul,ite_mul,zero_mul]
  rw [Finset.sum_add_distrib]
  simp [eval]

lemma carries (h : 1 < B) (x : Cyc r → ℤ) (e : enc h x = 0) :
    ∃ c : Cyc r → ℤ, ∀ t, x t + c t = B * c (t*jump r) := by
  have d (t : Cyc r) : (width B r:ℤ) ∣ eval B (fun s => x (t*s)) := by
    apply multiples h
    simpa [e] using equivariant h t⁻¹ x
  choose c hc using d
  refine ⟨c, fun t => ?_⟩
  have k := cycle_eval h x t
  rw [hc,hc] at k
  apply mul_left_cancel₀ (show (width B r:ℤ) ≠ 0 by exact_mod_cast (width_pos h).ne')
  rw [mul_add,add_comm,← k]; ac_rfl

end DigitTPP
