import ExtremeBalls.Support
import ExactTuza.Count

/-! Delete all defective rows and the stars of codimension-one cores carrying many defective rows. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def star (s : Sys ι V a b) (T : Finset V) := s.I.filter fun i => T ⊆ s.Q i
def bad (s : Sys ι V a b) := s.I.filter fun i => 1 ≤ #(s.holes i)
def heavy (s : Sys ι V a b) (m : ℕ) :=
  (s.Y.powersetCard (b-1)).filter fun F => m ≤ #(s.bad.filter fun i => F ⊆ s.Q i)
def dirty (s : Sys ι V a b) (m : ℕ) := s.bad ∪ (s.heavy m).biUnion s.star
def Clean (s : Sys ι V a b) (m : ℕ) (i : ι) := i ∈ s.I ∧ i ∉ s.dirty m
def Long (s : Sys ι V a b) (m : ℕ) := ∀ i ∈ s.I, 16*m ≤ #(s.B i)
def waste (b L : ℕ) := 1+b*L

lemma dirty_sub (s : Sys ι V a b) (m : ℕ) : s.dirty m ⊆ s.I := by
  intro i hi
  rcases mem_union.mp hi with he|he
  · exact (mem_filter.mp he).1
  obtain ⟨F,_,hf⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hf).1

lemma bad_bound (s : Sys ι V a b) : #s.bad ≤ s.D := by
  simpa only [bad,mul_one,D] using marked_count s.I (fun i => #(s.holes i)) 1

lemma star_bound (s : Sys ι V a b) (ht : #T=b-1) : #(s.star T) ≤ a+1 := by
  have hc : Crossed (s.star T) s.B (fun i => s.Q i \ T) := by
    refine ⟨fun i hi => (disj (mem_filter.mp hi).1).mono_right sdiff_subset,?_⟩
    intro i hi j hj he
    obtain ⟨x,hx,hq⟩ := cross_at (mem_filter.mp hi).1 (mem_filter.mp hj).1 he
    exact ⟨x,hx,mem_sdiff.mpr ⟨hq,fun h => miss (mem_filter.mp hi).1 hx ((mem_filter.mp hi).2 h)⟩⟩
  have hq (i) (hi : i ∈ s.star T) : #(s.Q i \ T) ≤ 1 := by
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    rw [card_sdiff_of_subset hs,s.width i hi,ht]
    omega
  simpa using hc.count (r:=a) (fun i hi => s.lim i (mem_filter.mp hi).1) hq

lemma heavy_size (h : T ∈ s.heavy m) : #T=b-1 :=
  (mem_powersetCard.mp (mem_filter.mp h).1).2

lemma heavy_count (s : Sys ι V a b) (m : ℕ) (hb : 0 < b) :
    #(s.heavy m)*m ≤ s.D*b := by
  refine le_trans ?_ (Nat.mul_le_mul_right b s.bad_bound)
  apply incidence (A:=fun i => (s.Q i).powersetCard (b-1))
  · intro F hf
    exact (mem_filter.mp hf).2.trans (card_le_card (fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,mem_powersetCard.mpr
        ⟨(mem_filter.mp hi).2,heavy_size hf⟩⟩))
  intro i hi
  rw [card_powersetCard,s.width i (mem_filter.mp hi).1,Nat.choose_symm hb]
  simp

lemma dirty_count (s : Sys ι V a b) (hb : 0 < b) (hl : a+b ≤ L*m) :
    #(s.dirty m) ≤ waste b L*s.D := by
  have hu : #((s.heavy m).biUnion s.star) ≤ #(s.heavy m)*(L*m) :=
    ToleranceClocks.support_bound fun _ ht => (s.star_bound (heavy_size ht)).trans (by omega)
  have hh : #(s.heavy m)*(L*m) ≤ s.D*b*L := by
    rw [mul_comm L,← mul_assoc]
    exact Nat.mul_le_mul_right L (s.heavy_count m hb)
  exact (card_union_le _ _).trans ((Nat.add_le_add s.bad_bound (hu.trans hh)).trans_eq
    (by unfold waste; ring))

end Sys

end ExactTuza
