import ExactTuza.Degree
import ExactTuza.Synchronize

/-! One block accounts for all but a linear charge per defect. Large-defect configurations can use the empty block. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def outsideCost (b L : ℕ) := b + b*waste b L + b^(b+2)*L^b

lemma residual (hb : 2 ≤ b) (hl : s.Long m) (hh : a+b ≤ L*m)
    (hg : ∀ i, s.Clean m i → s.Q i ⊆ T) :
    #(s.Y \ T)*m ≤ (b+b*waste b L)*s.D := by
  let U := s.Y \ T
  let Z := U \ s.rare m
  have h (y) (hy : y ∈ Z) :
      m ≤ #((s.dirty m).filter fun i => y ∈ s.Q i) := by
    obtain ⟨hy,hr⟩ := mem_sdiff.mp hy
    obtain ⟨hy,ht⟩ := mem_sdiff.mp hy
    refine (basic_degree hb hl hy hr).trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨by_contra fun hn => ht (hg i ⟨hi,hn⟩ he),he⟩
  have hs := incidence h (fun i hi => s.width_le i (s.dirty_sub m hi))
  have hu : #U ≤ #Z + #(s.rare m) := by
    have he := card_sdiff_add_card_inter U (s.rare m)
    have hm := card_le_card (show U ∩ s.rare m ⊆ s.rare m from inter_subset_right)
    unfold Z
    omega
  have ht := hs.trans (Nat.mul_le_mul_right b (s.dirty_count (by omega) hh))
  refine (Nat.mul_le_mul_right m hu).trans ?_
  rw [add_mul]
  exact (Nat.add_le_add ht (s.rare_size m)).trans_eq (by ring)

theorem region (hb : 2 ≤ b) (hm : b ≤ m) (hl : s.Long m) (hh : a+b ≤ L*m) :
    ∃ u : ℕ, u ≤ L*m ∧ (∀ i, s.Clean m i → u ≤ #(s.A i)) ∧
      #s.Y*m ≤ u*m+outsideCost b L*s.D := by
  by_cases hd : b^2*s.D < m^2
  · obtain ⟨T,ht,he,hg⟩ : ∃ T : Finset V, #T ≤ L*m ∧
        (∀ i, s.Clean m i → #T ≤ #(s.A i)) ∧ (∀ i, s.Clean m i → s.Q i ⊆ T) := by
      by_cases hc : ∃ i, s.Clean m i
      · obtain ⟨i,hi⟩ := hc
        have hh' : #(s.A i) ≤ L*m := by
          rw [card_A hi.1]
          exact le_trans (Nat.add_le_add_right (s.lim i hi.1) b) hh
        refine ⟨s.A i,hh',?_,?_⟩
        · exact fun j hj => (congrArg Finset.card (hi.common hj hm hd hl)).le
        exact fun j hj => by rw [hi.common hj hm hd hl]; exact subset_union_right
      exact ⟨∅,by simp,by simp,fun j hj => (hc ⟨j,hj⟩).elim⟩
    refine ⟨#T,ht,he,?_⟩
    have hs := residual hb hl hh hg
    have hu : #s.Y ≤ #T + #(s.Y \ T) := by
      have e := card_sdiff_add_card_inter s.Y T
      have h := card_le_card (show s.Y ∩ T ⊆ T from inter_subset_right)
      omega
    apply (Nat.mul_le_mul_right m hu).trans
    rw [add_mul]
    exact Nat.add_le_add_left (hs.trans
      (Nat.mul_le_mul_right s.D (Nat.le_add_right _ _))) _
  refine ⟨0,by omega,fun _ _ => Nat.zero_le _,?_⟩
  have hi := rest_size (by omega) (by omega) hl hh
  have hr : #s.Y ≤ #(s.rare m)+b^b*L^b*m := by
    have e := card_sdiff_add_card_inter s.Y (s.rare m)
    have h := card_le_card (show s.Y ∩ s.rare m ⊆ s.rare m from inter_subset_right)
    omega
  have hh' : b^b*L^b*m*m ≤ b^(b+2)*L^b*s.D := by
    rw [mul_assoc _ m m,← sq]
    exact (Nat.mul_le_mul_left _ (le_of_not_gt hd)).trans_eq (by rw [pow_add]; ring)
  refine (Nat.mul_le_mul_right m hr).trans ?_
  rw [add_mul,zero_mul,zero_add,outsideCost,add_mul,add_mul]
  exact Nat.add_le_add ((s.rare_size _).trans (Nat.le_add_right _ _)) hh'

end Sys

end ExactTuza
