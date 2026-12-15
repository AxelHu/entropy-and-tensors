import ExactTuza.Layers

/-! Indexed set-pair systems and single-exchange defects. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

structure Sys (ι V : Type) [DecidableEq V] (a b : ℕ) where
  I : Finset ι
  B : ι → Finset V
  Q : ι → Finset V
  cross : Crossed I B Q
  lim : ∀ i ∈ I, #(B i) ≤ a
  width : ∀ i ∈ I, #(Q i) = b

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def A (s : Sys ι V a b) (i : ι) := s.B i ∪ s.Q i
def Y (s : Sys ι V a b) := s.I.biUnion s.Q
def space (s : Sys ι V a b) := s.I.biUnion s.B ∪ s.Y
def sides (s : Sys ι V a b) := s.I.image s.Q
def weight (s : Sys ι V a b) (i : ι) := mass #(s.B i) b
def W (s : Sys ι V a b) := ∑ i ∈ s.I, s.weight i
def Z (s : Sys ι V a b) (R : Finset V) := ∑ i ∈ s.I, value (s.B i) (s.Q i) R
def holes (s : Sys ι V a b) (i : ι) :=
  (s.B i).filter fun x => ∃ y ∈ s.Q i, insert x ((s.Q i).erase y) ∉ s.sides
def D (s : Sys ι V a b) := ∑ i ∈ s.I, #(s.holes i)

lemma disj (hi : i ∈ s.I) : Disjoint (s.B i) (s.Q i) := s.cross.1 i hi

lemma miss (hi : i ∈ s.I) (hx : x ∈ s.B i) : x ∉ s.Q i :=
  disjoint_left.mp (disj hi) hx

lemma cross_at (hi : i ∈ s.I) (hj : j ∈ s.I) (he : i ≠ j) :
    ∃ v ∈ s.B i, v ∈ s.Q j := s.cross.2 _ hi _ hj he

lemma injective (hi : i ∈ s.I) (hj : j ∈ s.I) (he : s.Q i = s.Q j) : i=j := by
  by_contra hn
  obtain ⟨v,hv,hq⟩ := cross_at hi hj hn
  exact miss hi hv (he.symm ▸ hq)

lemma card_A (hi : i ∈ s.I) : #(s.A i) = #(s.B i) + b := by
  rw [A,card_union_of_disjoint (disj hi),s.width i hi]

lemma inside (hi : i ∈ s.I) : s.B i ∪ s.Q i ⊆ s.space :=
  union_subset_union (subset_biUnion_of_mem _ hi) (subset_biUnion_of_mem _ hi)

lemma width_le (s : Sys ι V a b) (i) (hi : i ∈ s.I) : #(s.Q i) ≤ b :=
  (s.width _ hi).le

lemma count (s : Sys ι V a b) : #s.I ≤ (a+b).choose b :=
  s.cross.count s.lim s.width_le

lemma W_le (s : Sys ι V a b) : s.W ≤ 1 := by
  refine le_trans (le_of_eq ?_) (bollobas (X:=s.space) s.cross
    (fun _ hi => subset_union_left.trans (inside hi))
    (fun _ hi => subset_union_right.trans (inside hi)))
  exact sum_congr rfl fun i hi => by rw [s.width i hi]; rfl

lemma avg_Z (p : ℝ) (s : Sys ι V a b) : avg p s.space s.Z = s.W := by
  unfold Z
  rw [avg_sum s.I (fun i => value (s.B i) (s.Q i))]
  exact sum_congr rfl fun i hi => by rw [avg_value p (disj hi) (inside hi),s.width i hi]; rfl

end Sys

end ExactTuza
