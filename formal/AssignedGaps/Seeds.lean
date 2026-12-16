import AssignedGaps.Circle
import AssignedGaps.Spacing

/-! Counting seeds of a rational rotation, uniformly over all translates. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

/-- A seed with starting phase s and width w. -/
def seeds (α s w : ℝ) : Times := {x | ∃ z : ℤ, s ≤ α*x-z ∧ α*x-z < s+w}

theorem rotate {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p) (x k : ℤ) :
    ∃ t ∈ Ico x (x+(p:ℤ)), ∃ z : ℤ, (a:ℝ)/p * t - z = (k:ℝ)/p := by
  have hc := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hap) (Nat.le_of_dvd ha h))))
  let u := Int.gcdA a p
  let v := Int.gcdB a p
  have he : 1 = (a:ℤ)*u + (p:ℤ)*v := by
    have h := Int.gcd_eq_gcd_ab a p
    rw [Int.gcd_natCast_natCast,hc.gcd_eq_one] at h;exact h
  have hpp : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  let w := k*u-x
  let t := x + w%p
  let z := -(k*v+(a:ℤ)*(w/(p:ℤ)))
  have ht : t ∈ Ico x (x+(p:ℤ)) := mem_Ico.mpr
     ⟨le_add_of_nonneg_right (Int.emod_nonneg _ hpp.ne'),add_lt_add_right
        (Int.emod_lt_of_pos w hpp) x⟩
  have hi : (a:ℤ)*t - z*p = k := by
    dsimp only [t,z]
    rw [Int.emod_def]
    dsimp only [w]
    linarith [congrArg (k * ·) he]
  have hi' : (a:ℝ)*t - z*p = k := by exact_mod_cast hi
  refine ⟨t,ht,z,?_⟩
  have hz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp; linarith

theorem full_period {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (x : ℤ) {s w : ℝ} (hs : 0 ≤ s) (hw : s+w ≤ 1) :
    w*p-1 ≤ count (seeds ((a:ℝ)/p) s w) x (x+p) := by
  let lo := ⌈s*p⌉
  let hi := ⌈(s+w)*p⌉
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  choose t ht z hz using rotate hp ha hap x
  have hs' (k : ℤ) (hk : k ∈ Ico lo hi) : s ≤ (k:ℝ)/p ∧ (k:ℝ)/p < s+w := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    rw [le_div_iff₀ hpp,div_lt_iff₀ hpp]
    exact ⟨(Int.le_ceil _).trans (Int.cast_le.mpr hl),Int.lt_ceil.mp hu⟩
  have upper : #(Ico lo hi) ≤ #((Ico x (x+(p:ℤ))).filter (· ∈ seeds ((a:ℝ)/p) s w)) := by
    refine card_le_card_of_injOn t ?_ ?_
    · intro k hk
      exact mem_filter.mpr ⟨ht k,z k,by rw [hz];exact hs' k hk⟩
    · intro j hj k hk he
      have huv := hs' j hj
      have hkv := hs' k hk
      have hh := hz j
      rw [he] at hh
      have h₁ : (↑(z j):ℝ) < (z k:ℝ)+1 := by linarith [hz k]
      have h₂ : (↑(z k):ℝ) < (z j:ℝ)+1 := by linarith [hz k]
      have hf : z j < z k + 1 := by exact_mod_cast h₁
      have hg : z k < z j + 1 := by exact_mod_cast h₂
      rw [show z j = z k by omega,hz k] at hh
      have hh' := (div_left_inj' hpp.ne').mp hh
      exact (Int.cast_injective hh').symm
  rw [cnt_eq_card]
  apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr upper)
  rw [Int.card_Ico]
  have hlo := Int.ceil_lt_add_one (s*p)
  have hhi := Int.le_ceil ((s+w)*p)
  have hbc : (↑hi:ℝ)-lo ≤ (↑(hi-lo).toNat:ℝ) := by
    rw [←Int.cast_sub]; exact_mod_cast (show hi - lo ≤ (↑(hi-lo).toNat:ℤ) by omega)
  unfold hi lo at *
  linarith
end

end AssignedGaps
