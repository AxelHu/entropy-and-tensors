import QuotientBaer.Plane
import QuotientBaer.Pivot
import QuotientBaer.Translate
import QuotientBaer.Finite

/-! The first uncountable bound is sufficient for self-injectivity of
every quotient, and the countable bound is not. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

theorem planes (R : Type u) [CommRing R] (k : ℵ₀ ≤ κ) :
    AllSI R κ ↔ RegularPowers R ∧ Plane R κ := by
  rw [criterion]
  exact ⟨fun v => ⟨v.powers k,v.plane k⟩,fun h => h.2.solves h.1⟩

lemma Solves.paste (h : Solves R ℵ₀) : Paste R :=
  CountableCorner.paste (h.powers le_rfl) (fun _ _ => h.plane le_rfl _ (size_range _ _))

lemma Solves.finite (h : Solves R ℵ₁) : (Gap.Maxs R).Finite :=
  Gap.finite_maxs (h.powers aleph0_lt_aleph_one.le) (h.mono aleph0_lt_aleph_one.le).paste
    (fun x y => h.plane aleph0_lt_aleph_one.le _ (axes_size x y))

lemma Solves.unrestricted (h : Solves R ℵ₀) (j : (Gap.Maxs R).Finite) :
    ∀ κ : Cardinal.{u}, Solves R κ := by
  have g := all_ideals (h.powers le_rfl) (h.arithmetic le_rfl) j
  exact fun _ I U _ => h I U (plane_small g _)

theorem jump (R : Type u) [CommRing R] :
    AllSI R ℵ₁ ↔ AllSI R ℵ₀ ∧ (Gap.Maxs R).Finite := by
  simp only [criterion]
  exact ⟨fun v => ⟨v.mono aleph0_lt_aleph_one.le,v.finite⟩,
    fun h => h.1.unrestricted h.2 _⟩

theorem full (R : Type u) [CommRing R] :
    AllSI R ℵ₁ ↔ ∀ κ : Cardinal.{u}, AllSI R κ := by
  simp only [criterion]
  exact ⟨fun v => (v.mono aleph0_lt_aleph_one.le).unrestricted v.finite,fun h => h _⟩

theorem from_countable (h : Test R ℵ₀) : AllSI R ℵ₀ :=
  (planes R le_rfl).mpr ⟨(local_data h).powers,fun _ q => good (h _ size_top _ q)⟩

def Universal (R : Type u) [CommRing R] : Prop :=
  ∀ I : Ideal R, ∀ J : Ideal (R ⧸ I), ∀ f : J →ₗ[R ⧸ I] R ⧸ I,
    ∃ t : R ⧸ I, ∀ x : J, x.val*t = f x

theorem universal (R : Type u) [CommRing R] : AllSI R ℵ₁ ↔ Universal R := by
  constructor
  · intro h I J f
    have q : Size J (#(R ⧸ I)) := ⟨(J : Set (R ⧸ I)),mk_set_le _,span_eq _⟩
    exact (full R).mp h _ I J q f
  exact fun v I J _ => v I J

theorem transfer (R : Type u) [CommRing R] :
    Test R ℵ₁ ↔ Test R ℵ₀ ∧ AllSI R ℵ₁ := by
  constructor
  · intro h
    exact ⟨smaller h,(planes R aleph0_lt_aleph_one.le).mpr
      ⟨(local_data (smaller h)).powers,fun _ q => good (h _ size_top _ q)⟩⟩
  rintro ⟨h,k⟩
  have l := local_data h
  exact (first_uncountable R).mpr
    ⟨l.arithmetic,dcc l.powers l.principal ((jump R).mp k).2⟩

#print axioms universal
#print axioms transfer
#print axioms jump
#print axioms full
#print axioms planes
end
end QuotientBaer
