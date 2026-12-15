import ExactTuza.System

/-! Counting short sides by the number of vertices they bring from outside a prescribed set. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def rivals (s : Sys ι V a b) (T : Finset V) := s.I.filter fun i => ¬ s.Q i ⊆ T

def extra (s : Sys ι V a b) (T : Finset V) (i : ι) := #(s.Q i \ T)

lemma extra_range (hi : i ∈ s.rivals T) : s.extra T i ∈ Icc 1 b := by
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_Icc.mpr ⟨card_pos.mpr (sdiff_nonempty.mpr hn),
    (card_le_card sdiff_subset).trans_eq (s.width _ hi)⟩

lemma extra_size (hi : i ∈ s.I) : s.extra T i + #(s.Q i ∩ T) = b :=
  (card_sdiff_add_card_inter _ _).trans (s.width _ hi)

lemma union_extra (s : Sys ι V a b) (i : ι) (T : Finset V) :
    #(T ∪ s.Q i) = #T + s.extra T i := by
  have e := card_union_add_card_inter T (s.Q i)
  rw [inter_comm] at e
  have h := card_sdiff_add_card_inter (s.Q i) T
  unfold extra
  omega

lemma profile_bound {F : Finset ι} {ℓ : ℕ} (hf : F ⊆ s.I)
    (hl : ∀ i ∈ F, s.extra T i = ℓ) (hh : ∀ i ∈ F, s.Q i ∩ T = R) :
    #F ≤ (a+ℓ).choose ℓ := by
  have hc : Crossed F s.B (fun i => s.Q i \ T) := by
    refine ⟨fun i hi => (disj (hf hi)).mono_right sdiff_subset,?_⟩
    intro i hi j hj he
    obtain ⟨x,hx,hq⟩ := cross_at (hf hi) (hf hj) he
    refine ⟨x,hx,mem_sdiff.mpr ⟨hq,?_⟩⟩
    intro ht
    have h : x ∈ s.Q j ∩ T := mem_inter.mpr ⟨hq,ht⟩
    rw [hh j hj,← hh i hi] at h
    exact miss (hf hi) hx (mem_inter.mp h).1
  exact hc.count (fun i hi => s.lim i (hf hi)) (fun i hi => (hl i hi).le)

lemma rival_count (s : Sys ι V a b) (ht : #T=b+1) {ℓ : ℕ} (hl : ℓ ∈ Icc 1 b) :
    #((s.rivals T).filter (fun i => s.extra T i = ℓ)) ≤ ((a+b)*(b+1)^2)^ℓ := by
  let F := (s.rivals T).filter fun i => s.extra T i = ℓ
  let U := T.powersetCard (b-ℓ)
  have hf : F ⊆ s.I := (filter_subset _ _).trans (filter_subset _ _)
  have he (i) (hi : i ∈ F) : s.extra T i = ℓ := (mem_filter.mp hi).2
  have hu (i) (hi : i ∈ F) : s.Q i ∩ T ∈ U := by
    have h := extra_size (T:=T) (hf hi)
    rw [he i hi] at h
    exact mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩
  have hm (R) (_ : R ∈ U) : #({i ∈ F | s.Q i ∩ T = R}) ≤ (a+ℓ).choose ℓ :=
    profile_bound ((filter_subset _ _).trans hf) (fun i hi => he i (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2)
  have hc := sum_le_sum hm
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hu,sum_const,smul_eq_mul,
    show #U = (b+1).choose (ℓ+1) by
      unfold U
      rw [card_powersetCard,ht,show b-ℓ = b+1-(ℓ+1) by omega,Nat.choose_symm
        (Nat.add_le_add_right (mem_Icc.mp hl).2 1)]] at hc
  rw [mul_pow,← pow_mul]
  refine hc.trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul
    ((Nat.choose_le_choose ℓ (Nat.add_le_add_left (mem_Icc.mp hl).2 a)).trans (Nat.choose_le_pow _ _))
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega)
      (by have := (mem_Icc.mp hl).1; omega)))

end Sys

end ExactTuza
