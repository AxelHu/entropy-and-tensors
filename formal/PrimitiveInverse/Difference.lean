import PrimitiveInverse.Frame

/-! A finite collection of translates detects any nonzero
polynomial in the primitive coordinates. Each translate changes
only coordinates on which the chosen witness is nonzero. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

def erase (R : Finset κ) (y : B.Point) : B.Point :=
  fun j => if Disjoint R (B.loc j) then y j else 0

def Uses {α : Type} (D : Finset B.Idx) (P : B.Point → α) : Prop :=
  ∀ x y : B.Point, (∀ j ∈ D, x j = y j) → P x = P y

def Cyl {α : Type} (P : B.Point → α) := ∃ D : Finset B.Idx, B.Uses D P

/-- Stripping a position off the first summand is a first difference
in the second. This is the only polynomial identity needed below. -/
def Rule (s : Finset κ) (P : B.Point → ZMod p) : Prop :=
  ∀ i y v, P (B.erase {i} y + v) =
    if i ∈ s then P (y+v) - P (y+B.erase {i} v) else P (y+v)

variable {B} {P Q : B.Point → ZMod p} {a : Finset κ}

lemma erase_insert (y : B.Point) (R : Finset κ) (i : κ) :
    B.erase {i} (B.erase R y) = B.erase (insert i R) y := by
  funext j
  simp only [erase,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
  split_ifs <;> simp_all

lemma erase_empty (v : B.Point) : B.erase ∅ v = v := by
  funext j;simp [erase]

lemma erase_t (v : B.Point) : B.erase t v = 0 := by
  funext j
  obtain ⟨i,hi⟩ := j.1.property
  have hd : ¬ Disjoint t (B.loc j) :=
    fun h => Finset.disjoint_left.mp h (B.subset j hi) hi
  simp [erase,hd]

lemma Rule.add (h : B.Rule s P) (h' : B.Rule s Q) : B.Rule s (P+Q) := by
  intro i y v;rw [Pi.add_apply,h,h']
  split_ifs <;> simp only [Pi.add_apply]
  abel

lemma Rule.smul (h : B.Rule s P) (a : ZMod p) : B.Rule s (a • P) := by
  intro i y v
  simp only [Pi.smul_apply,h i y v]
  split_ifs <;> simp [mul_sub]

lemma Rule.ignore (h : B.Rule s P) {i : κ} (hi : i ∉ s) (y v : B.Point) :
    P (y+B.erase {i} v) = P (y+v) := by
  rw [add_comm,h,if_neg hi,add_comm]

lemma Rule.mul (h : B.Rule s P) (h' : B.Rule a Q) (hd : Disjoint s a) :
    B.Rule (s ∪ a) (P*Q) := by
  intro i y v
  rw [Pi.mul_apply,h,h']
  by_cases hi : i ∈ s
  · have hn := Finset.disjoint_left.mp hd hi
    simp only [Pi.mul_apply,if_pos hi,if_neg hn,if_pos (Finset.mem_union_left _ hi),
      h'.ignore hn,sub_mul]
  by_cases hj : i ∈ a
  · simp only [Pi.mul_apply,if_neg hi,if_pos hj,if_pos (Finset.mem_union_right _ hj),
      h.ignore hi,mul_sub]
  simp [hi,hj]

lemma Rule.detect (h : B.Rule t P) {v : B.Point} (hv : P v ≠ 0) (y : B.Point) :
    ∃ R : Finset κ, P (y + B.erase R v) ≠ 0 := by
  by_contra! hn
  have hz : ∀ S : Finset κ, S ⊆ t → ∀ R, P (B.erase S y + B.erase R v) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ R;rw [erase_empty,hn]
    | @insert i S _ ih =>
      intro hs R
      obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp hs
      rw [←erase_insert,h,if_pos hi,erase_insert,ih hs,ih hs,sub_zero]
  apply hv
  simpa only [erase_t,erase_empty,zero_add] using hz t (Finset.Subset.refl _) ∅

end Frame

end
end PrimitiveInverse
