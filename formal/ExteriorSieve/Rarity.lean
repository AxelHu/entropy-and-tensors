import ExteriorSieve.Conditioning

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

structure Window (q n r h T u L g : ℕ) : Prop where
  tn : 0 < T
  full : 1 + u + r ≤ n
  sep : 2*L+6*r+4*u ≤ n
  ct : T ≤ q^u
  cn : n+1 ≤ q^u
  small : g + (6*r+4*u+(h+2))*(h+2) ≤ (h+2)*n
  big : g + (r*r*T+(u+L)*L) ≤ L*n
  short : g + (u*(2^h*(h+2))+(2^h*(h+2))*r*(h+2)) ≤ (h+2)*n

def census (h L : ℕ) := (2^h*(h+2)+2) * (2*L+1) * 2

variable [Fintype ι] [Fintype K] [FiniteDimensional K W] [Finite W]
  {u L g : ℕ}

lemma rarity (F : ι ≃ Grass K n (finrank K W))
    (hw : Window (Nat.card K) n (finrank K W) h T u L g) (hj : j < T) :
    (failures (gate (fun i => (F i).val) (h+2) T) j).card * j.factorial *
      Nat.card K ^ g ≤ census h L * (Fintype.card ι) ^ j := by
  have hju : Nat.card (Fin j) ≤ Nat.card K ^ u := by
    rw [Nat.card_fin]
    exact hj.le.trans hw.ct
  have hnz : g + ((finrank K W * finrank K W * Nat.card (Fin j)) + (u+L)*L) ≤ L*n := by
    apply le_trans _ hw.big
    rw [Nat.card_fin]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj.le) _) _
  have ha := nonfree_bound (K := K) (W := W) (h := h) (a := h+2)
      (by omega) (by omega) hw.sep hju hw.cn hw.small hnz hw.short
  have hb := (Nat.mul_le_mul_right _ (bad_from_frames F h T j F.injective hj)).trans ha
  have hc := condition_full (K := K) (W := W) (hj.le.trans hw.ct) hw.full
  rw [←frame_card,←Nat.card_congr F,Nat.card_eq_fintype_card (α := ι),mul_pow] at hc
  haveI : Finite (W ≃ₗ[K] W) := Finite.of_injective
    (fun f : W ≃ₗ[K] W => (f : W → W)) DFunLike.coe_injective
  haveI : Nonempty (W ≃ₗ[K] W) := ⟨LinearEquiv.refl K W⟩
  refine Nat.le_of_mul_le_mul_right ?_
    (pow_pos (Nat.card_pos (α := W ≃ₗ[K] W)) j)
  rw [mul_right_comm _ (Nat.card K ^ g) _]
  refine le_trans hb ?_
  unfold census
  rw [mul_assoc _ _ (Nat.card (W ≃ₗ[K] W)^j), mul_assoc _ 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

lemma rarity_real {q N o : ℕ} (hq : 0 < q)
    (h : o * j.factorial * q^g ≤ census T L * N^j) :
    (o : ℝ) ≤ ((census T L : ℝ) / (q : ℝ)^g) * ((N : ℝ)^j / j.factorial) := by
  rw [div_mul_div_comm,le_div_iff₀ (by positivity),←mul_assoc,mul_right_comm]
  exact_mod_cast h

end ExteriorSieve
end
