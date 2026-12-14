import PrimitiveInverse.Ideal

/-! If all rows belong to a finite ideal, express the standard
basis rows and extend the remaining factors linearly in the row
variable. There is no need for the initial choice to be linear. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

namespace Frame
variable (B : Frame u p n t)

variable (D : Finset B.Idx) (T : Word p n) (i : κ) (r : ℕ)

def row (y : ∀ r, Data p (n r)) : Word p n := fun r x => T r (input i x (y r))

def RowOK (y : Data p (n r)) :=
  ∃ g : D → Data p (n r) → ZMod p, (∀ j : D, Multi (t \ B.loc j) (g j)) ∧
    (fun x => T r (input i x y)) = ∑ j : D, B.atoms j r * g j

lemma all_rows (hall : ∀ y, row T i y ∈ B.ideal D t) :
    ∀ᶠ r in u, ∀ y, B.RowOK D T i r y := by
  let y := fun r => Classical.epsilon (fun z => ¬B.RowOK D T i r z)
  obtain ⟨g,hg,he⟩ := hall y
  filter_upwards [he] with r hr z
  by_contra hz
  have hy : ¬ B.RowOK D T i r (y r) := Classical.epsilon_spec
    (p:=fun z => ¬ B.RowOK D T i r z) ⟨z,hz⟩
  apply hy
  refine ⟨fun j => g j r,?_,hr⟩
  intro j
  have h := hg j
  rw [factors,if_pos (B.subset j)] at h
  exact forms_at h r

def Rest (g : D → Data p (n r) → ZMod p) :=
  ∀ j : D, Multi (insert i (t \ B.loc j)) (g j)

lemma extend_rows (hi : i ∉ t) (hT : T ∈ forms p n (insert i t))
    (hall : ∀ y, B.RowOK D T i r y) :
    ∃ g, B.Rest D i r g ∧ T r = ∑ j : D, B.atoms j r * g j := by
  choose a ha he using fun k : Fin (n r i) => hall (Free.unit p (n r) i k)
  let g := fun (j : D) (x : Data p (n r)) => ∑ k : Fin (n r i), x i k • a k j x
  refine ⟨g,?_,?_⟩
  · intro j
    have hh : i ∉ t \ B.loc j := fun h => hi (Finset.mem_sdiff.mp h).1
    constructor
    · intro l hl x y z;unfold g;rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (Free.attach hh (ha k j) k).1 l hl x y z
    · intro l hl x y;unfold g
      exact Finset.sum_congr rfl fun k _ => (Free.attach hh (ha k j) k).2 l hl x y
  · funext x
    rw [Free.expansion ((forms_at hT r).1 i (Finset.mem_insert_self _ _)) x]
    have h : ∀ k, T r (input i x (Free.unit p (n r) i k)) =
        ∑ j : D, B.atoms j r x * a k j x := by
      intro k
      simpa only [Finset.sum_apply,Pi.mul_apply] using congrFun (he k) x
    simp only [h,Finset.smul_sum,Finset.sum_apply,Pi.mul_apply,g,
      Finset.mul_sum,mul_smul_comm]
    exact Finset.sum_comm

end Frame

end
end PrimitiveInverse
