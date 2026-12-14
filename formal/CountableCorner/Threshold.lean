import Mathlib.LinearAlgebra.Basis.Prod
import CountableCorner.Size

/-! The first uncountable presentation bound is conclusive, and even
its use is confined to one relation plane. -/
namespace CountableCorner
open LayerCriterion Cardinal Submodule
noncomputable section
universe u
variable {R : Type u} [CommRing R]

structure LocalData (R : Type u) [CommRing R] : Prop where
  arithmetic : Arithmetic R
  powers : RegularPowers R
  principal : ∀ m : Ideal R, m.IsMaximal → Principal m
  patchable : Paste R
  exceptions : (Bad R).Finite
  pointed : ∀ m : Ideal R, m.IsMaximal → ¬FieldAt m → PPoint m

theorem local_data (h : Test R ℵ₀) : LocalData R := by
  have c : Arithmetic R :=
    (image_classification R).mpr fun a b => h _ size_top _ (box_size a b)
  have l (I J : Type) [Countable I] [Countable J] (r : J → I →₀ R) :
      SplitImage (fun _ : Bool => q r) := by
    letI := Module.Free.of_basis (Finsupp.basisSingleOne : Module.Basis I R (I →₀ R))
    exact h _ (free_size I) _ (size_range _ r)
  have d : RegularPowers R := fun p => Power.stops (l _ _ (Power.rows p))
  exact ⟨c,d,fun m hm => principal hm.isPrime d (c m hm) (fun _ _ => l _ _ _),
    paste d (fun _ _ => good (h _ size_top _ (size_range _ _))),
    finite_bad d (fun _ _ => l _ _ _),
    fun m hm => point hm d (fun a e => good (h _ size_top _ (point_size a e)))⟩

lemma smaller (h : Test R ℵ₁) : Test R ℵ₀ := by
  rintro X _ _ _ k U ⟨s,u,q⟩
  exact h X k U ⟨s,u.trans aleph0_lt_aleph_one.le,q⟩

theorem first_uncountable (R : Type u) [CommRing R] :
    Test R ℵ₁ ↔ Arithmetic R ∧ Chase.Stops R := by
  constructor
  · intro h
    have l := local_data (smaller h)
    have f := Gap.finite_maxs l.powers l.patchable
      (fun x y => good (h _ size_top _ (axes_size x y)))
    exact ⟨l.arithmetic,dcc l.powers l.principal f⟩
  rintro ⟨a,d⟩ X _ _ _ _ U _
  exact split_image _ (arbitrary_split _ a d)

theorem broad (R : Type u) [CommRing R] :
    Test R ℵ₁ ↔ RepeatedImage R :=
  (first_uncountable R).trans (unrestricted_image R).symm

#print axioms local_data
#print axioms first_uncountable

end
end CountableCorner
