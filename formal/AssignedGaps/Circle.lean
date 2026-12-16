import AssignedGaps.Counts
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-! Simultaneous rational phases with a uniform prime denominator. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section

private def box (K : ℕ) (hK : 0 < K) (u : ℝ) : Fin K :=
  ⟨⌊(K:ℝ)*Int.fract u⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one u)
      (by exact_mod_cast hK : (0:ℝ) < K)⟩

private theorem same_box {K : ℕ} {hK : 0 < K} {u v : ℝ}
    (h : box K hK u = box K hK v) :
    |(u-v) - (↑(⌊u⌋-⌊v⌋:ℤ):ℝ)| < 1/(K:ℝ) := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have he : ⌊(K:ℝ)*Int.fract u⌋₊ = ⌊(K:ℝ)*Int.fract v⌋₊ := congrArg Fin.val h
  have hu := Nat.floor_le (mul_nonneg hk.le (Int.fract_nonneg u))
  have hv := Nat.floor_le (mul_nonneg hk.le (Int.fract_nonneg v))
  have hu' := Nat.lt_floor_add_one (K*Int.fract u)
  have hv' := Nat.lt_floor_add_one (K*Int.fract v)
  rw [he] at hu hu'
  rw [show (u-v)-(↑(⌊u⌋-⌊v⌋:ℤ):ℝ) = Int.fract u - Int.fract v by
          push_cast;linarith [Int.floor_add_fract u, Int.floor_add_fract v]]
  rw [lt_div_iff₀ hk,←abs_of_pos hk,←abs_mul,abs_lt]
  constructor <;> linarith

theorem simultaneous (J : ℕ) {η : ℝ} (hp : 0 < η) :
    ∃ p : ℕ, p.Prime ∧ (1:ℝ)/p < η ∧
     ∀ q : ℕ → ℤ, ∃ a : ℕ, 0 < a ∧ a < p ∧ (a:ℝ)/p < η ∧
         ∀ j < J, ∃ z : ℤ, |(a:ℝ)/p * q j - z| < η := by
  obtain ⟨K,h⟩ := exists_nat_gt (1/η)
  have hk : (0:ℝ) < K := lt_trans (by positivity) h
  have hK : 0 < K := by exact_mod_cast hk
  have he : (1:ℝ)/K < η := by rw [div_lt_iff₀ hk];rw [mul_comm];exact (div_lt_iff₀ hp).mp h
  obtain ⟨p,hpp,hp'⟩ := Nat.exists_infinite_primes (K*K^J+1)
  have hpp' : K*K^J < p := hpp
  have hpk : K^J < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hK) hpp'
  have hkp : K ≤ p := (Nat.le_mul_of_pos_right _ (pow_pos hK J)).trans hpp'.le
  refine ⟨p,hp',lt_of_le_of_lt (one_div_le_one_div_of_le hk (by exact_mod_cast hkp)) he,?_⟩
  intro q
  let F (x : Fin (K^J+1)) (j : Fin J) : Fin K :=
      box K hK ((x.val:ℝ)/p * q j.val)
  obtain ⟨x,y,hxy,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt F
      (by simp)
  have aux (i k : Fin (K^J+1)) (hki : k < i) (hf : F i = F k) :
      0 < i.val-k.val ∧ i.val-k.val < p ∧
      ((↑(i.val-k.val:ℕ):ℝ)/p < η) ∧
       ∀ j < J, ∃ z : ℤ, |(↑(i.val-k.val:ℕ):ℝ)/p * q j - z| < η := by
    have hd : k.val < i.val := hki
    have hi : i.val-k.val ≤ K^J := by omega
    refine ⟨by omega,by omega,lt_trans ?_ he,?_⟩
    · have hppos : (0:ℝ) < p := by exact_mod_cast hp'.pos
      rw [div_lt_div_iff₀ hppos hk,one_mul,mul_comm]
      exact_mod_cast (lt_of_le_of_lt (Nat.mul_le_mul_left K hi) hpp')
    · intro j hj
      have hh := same_box (show box K hK (i.val / (p:ℝ) * q j) =
           box K hK (k.val / (p:ℝ) * q j) from congrFun hf ⟨j,hj⟩)
      rw [Nat.cast_sub hd.le,sub_div,sub_mul]
      exact ⟨_,hh.trans he⟩
  rcases lt_or_gt_of_ne hxy with hl|hl
  · exact ⟨_,aux y x hl heq.symm⟩
  · exact ⟨_,aux x y hl heq⟩
end

end AssignedGaps
