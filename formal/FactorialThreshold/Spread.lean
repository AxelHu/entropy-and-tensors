import FactorialThreshold.Points

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma more_points {q d r : ℕ} (hq : 2 ≤ q) (hd : d < r) :
    2*(q^d-1) ≤ q^r-1 := by
  have hh : 2*q^d ≤ q^r := calc
    _ ≤ q*q^d := Nat.mul_le_mul_right _ hq
    _ = q^(d+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hd
  omega

lemma more_points_ratio {q d r : ℕ} (hq : 2 ≤ q) (hd : d ≤ r) :
    r*(q^d-1) ≤ d*(q^r-1) := by
  by_cases h0 : d = 0
  · simp [h0]
  induction r,hd using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    calc
      _ ≤ (2*r)*(q^d-1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(r*(q^d-1)) := by rw [mul_assoc]
      _ ≤ 2*(d*(q^r-1)) := Nat.mul_le_mul_left _ ih
      _ = d*(2*(q^r-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (more_points hq (Nat.lt_succ_self r))

variable [Finite K]

lemma two_field (K : Type) [Field K] [Finite K] : 2 ≤ Nat.card K :=
  by letI := Fintype.ofFinite K; rw [Nat.card_eq_fintype_card]
     exact Fintype.one_lt_card

lemma spread (hr : uniform s r) :
    width s * (Nat.card K ^ r - 1) ≤ r * (shadow s).card := by
  induction s using Finset.induction_on with
  | empty =>
    have hc : width (∅ : Finset (Submodule K V)) = 0 := by
      simpa [width,common] using cod_add (⊤ : Submodule K V)
    simp [hc]
  | @insert H s _ ih =>
    have hH := hr H (mem_insert_self ..)
    have h1 := ih (fun _ hx => hr _ (mem_insert_of_mem hx))
    have h2 : width (insert H s) + cod (H ⊔ common s) = r + width s := by
      rw [width,common_insert,cod_lattice,hH]
      rfl
    have h3 := card_union_add_card_inter (points H) (shadow s)
    have h4 : (points H ∩ shadow s).card ≤ Nat.card K ^ cod (H ⊔ common s) - 1 := by
      rw [← card_points,←points_inter]
      exact card_le_card (inter_subset_inter (Subset.refl _) (shadow_sub s))
    have h5 := more_points_ratio (two_field K) (show cod (H ⊔ common s) ≤ r from
      (cod_antitone le_sup_left).trans hH.le)
    rw [card_points,hH] at h3
    have h6 : shadow (insert H s) = points H ∪ shadow s := by simp [shadow]
    rw [h6]
    nlinarith only [h1,congrArg (· * (Nat.card K ^ r - 1)) h2,congrArg (r * ·) h3,
      Nat.mul_le_mul_left r h4,h5]

lemma spread_two (hr : uniform s r) (hc : 1 < s.card) :
    3 * (Nat.card K ^ r - 1) ≤ 2 * (shadow s).card := by
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp hc
  have ha := hr _ hA
  have hb := hr _ hB
  have h1 := more_points (two_field K) (different hne ha hb)
  have h2 := card_union_add_card_inter (points A) (points B)
  rw [points_inter,card_points,card_points,card_points,ha,hb] at h2
  have h3 := card_le_card (union_subset (point_sub hA) (point_sub hB))
  omega


end FactorialThreshold
end
