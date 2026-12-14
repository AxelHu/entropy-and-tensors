import CountableCorner.Size
import CountableCorner.Exact

/-! A cardinal Baer criterion, a simultaneous test by linear equations,
and the primitive vector condition on relation planes. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

def SI (R : Type u) [CommRing R] (κ : Cardinal.{u}) : Prop :=
  ∀ J : Ideal R, Size J κ → ∀ f : J →ₗ[R] R, ∃ t : R, ∀ x : J, x.val*t = f x

def AllSI (R : Type u) [CommRing R] (κ : Cardinal.{u}) : Prop :=
  ∀ I : Ideal R, SI (R ⧸ I) κ

def Consistent (I : Ideal R) (U : Submodule R (R × R)) : Prop :=
  ∀ z ∈ U, z.1 ∈ I → z.2 ∈ I

def Scalar (I : Ideal R) (U : Submodule R (R × R)) : Prop :=
  ∃ t : R, ∀ z ∈ U, z.2 - z.1*t ∈ I

def Solves (R : Type u) [CommRing R] (κ : Cardinal.{u}) : Prop :=
  ∀ I : Ideal R, ∀ U : Submodule R (R × R), Size U κ → Consistent I U → Scalar I U

def Plane (R : Type u) [CommRing R] (κ : Cardinal.{u}) : Prop :=
  ∀ U : Submodule R (R × R), Size U κ → GoodPlane U

lemma lower {X : Type u} [AddCommGroup X] [Module R X] {H : Submodule R X}
    {κ' : Cardinal.{u}} (q : Size H κ) (d : κ ≤ κ') : Size H κ' := by
  obtain ⟨s,u,v⟩ := q
  exact ⟨s,u.trans d,v⟩

lemma image_size {X Y : Type u} [AddCommGroup X] [Module R X]
    {S : Type u} [CommRing S] {σ : R →+* S} [RingHomSurjective σ]
    [AddCommGroup Y] [Module S Y] {H : Submodule R X} (q : Size H κ) (f : X →ₛₗ[σ] Y) :
    Size (H.map f) κ := by
  obtain ⟨s,u,rfl⟩ := q
  rw [map_span]
  exact ⟨_,(mk_image_le).trans u,rfl⟩

lemma Solves.mono {κ' : Cardinal.{u}} (h : Solves R κ) (d : κ' ≤ κ) : Solves R κ' :=
  fun I U q => h I U (lower q d)

lemma Plane.mono {κ' : Cardinal.{u}} (h : Plane R κ) (d : κ' ≤ κ) : Plane R κ' :=
  fun U q => h U (lower q d)

end
end QuotientBaer
