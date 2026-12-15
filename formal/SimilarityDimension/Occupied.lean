import SimilarityDimension.Lacunary

/-! The number of active moving answers is bounded by a polynomial in the arithmetic data. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

open SimilarityOverlap.Scales
variable {D : Finset ℝ} {H L M : ℕ}

variable {s a : ℕ} {S : Finset ℕ} {X : Ω → I → ℝ}

lemma gap_occupied (h : Occupies X a s S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+a+1 ≤ j)
    (hc : ∀ x i, Comb D H (X x i)) (hm : Fintype.card (Ω×Ω×I) ≤ 2^M) (hl : H+H ≤ 2^L) :
    S.card ≤ (M+L+2)*D.card := by
  rcases S.eq_empty_or_nonempty with h0|h0
  · simp [h0]
  haveI : Nonempty (Ω×Ω×I) := by
    obtain ⟨j,hj⟩ := h0
    obtain ⟨x,y,i,_⟩ := h j hj
    exact ⟨x,y,i⟩
  let g (p : Ω×Ω×I) := X p.1 p.2.2-X p.2.1 p.2.2
  have he (j : ℕ) : ∃ p : Ω×Ω×I, j ∈ S → 1 ≤ 4^(s+j+a)*g p ∧ 4^(s+j)*g p ≤ 1 := by
    by_cases hj : j ∈ S
    · obtain ⟨x,y,i,hi⟩ := h j hj
      exact ⟨(x,y,i),fun _ => hi⟩
    exact ⟨Classical.arbitrary _,fun hj' => (hj hj').elim⟩
  choose p hp using he
  have hpos (j) (hj : j ∈ S) : 0 < g (p j) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (hp j hj).1) (by positivity)
  have hg (i) (hi : i ∈ S) (j) (hj : j ∈ S) (he : i < j) : 2*g (p j) ≤ g (p i) := by
    apply le_of_mul_le_mul_left _ (show 0 < (4:ℝ)^(s+i+a) by positivity)
    refine le_trans ?_ (hp i hi).1
    refine le_trans ?_ (hp j hj).2
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hpos _ hj).le
    have hh := hs i hi j hj he
    refine le_trans ?_ (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num)
      (show s+i+a+1 ≤ s+j by omega))
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  refine count_jumps (fun j => g (p j)) (fun j _ => (hc _ _).sub (hc _ _)) hpos hg ?_ hl
  refine le_trans ?_ hm
  rw [←card_univ]
  refine card_le_card_of_injOn p (fun _ _ => mem_univ _) ?_
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · have hk := hg i hi j hj h
    rw [e] at hk
    linarith [hpos j hj]
  · exact h
  · have hk := hg j hj i hi h
    rw [e] at hk
    linarith [hpos j hj]

theorem count_occupied (h : Occupies X a s S)
    (hc : ∀ x i, Comb D H (X x i)) (hm : Fintype.card (Ω×Ω×I) ≤ 2^M) (hl : H+H ≤ 2^L) :
    S.card ≤ (a+1)*((M+L+2)*D.card) := by
  have ht (i) (_ : i ∈ S) : i%(a+1) ∈ range (a+1) :=
    mem_range.mpr (Nat.mod_lt _ (by omega))
  have hz := sum_fiberwise_of_maps_to ht (fun _ => 1 : ℕ → ℕ)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hz
  rw [←hz]
  have he : (a+1)*((M+L+2)*D.card) = ∑ _ ∈ range (a+1), ((M+L+2)*D.card) := by simp
  rw [he]
  refine sum_le_sum (fun _ _ => gap_occupied (a:=a) (s:=s)
    (fun j hj => h j (mem_filter.mp hj).1) ?_ hc hm hl)
  intro i hi j hj hij
  have he : i ≡ j [MOD a+1] := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have ha := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((Nat.modEq_iff_dvd' hij.le).mp he)
  omega

end SimilarityDimension
