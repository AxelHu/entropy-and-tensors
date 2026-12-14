import LayerPacking.Estimate
import LayerPacking.Rows

/-! The weighted prime-power conclusion, including the passage from layers
to an actual expansion. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def Paid (T : Tri X Y Z W) (a : ℝ) :=
  ∃ (l : List (Row (Nat.card W) X (Pair Y Z W)))
    (m : List (Row (Nat.card W) Y (Pair Z X W)))
    (n : List (Row (Nat.card W) Z (Pair X Y W))),
    bill l + bill m + bill n ≤ a ∧
    ∀ x y z, T x y z = expand l x y z + expand m y z x + expand n z x y

variable [Finite X] [Finite Y] [Finite Z]

omit [Finite Y] [Finite Z] in
lemma pay_quotient (A : Submodule ℤ X) (f : Tri (X ⧸ A) Y Z W) :
    ∃ l : List (Row (Nat.card W) X (Pair Y Z W)),
      bill l ≤ vol X - vol A ∧ ∀ x y z, f (A.mkQ x) y z = expand l x y z := by
  haveI : Finite (X ⧸ A) := Finite.of_surjective _ A.mkQ_surjective
  obtain ⟨l,h,e⟩ := whole (d:=Nat.card W) f A.mkQ (by
    intro x;ext y z;exact card_nsmul_eq_zero')
  rw [vol,quotient_size] at h
  exact ⟨l,h,fun x y z => LinearMap.congr_fun (LinearMap.congr_fun (e x) y) z⟩

variable {T : Tri X Y Z W} {a : ℝ}

theorem pay (h : Packed T a) : Paid T a := by
  obtain ⟨A,B,C,c,e⟩ := h
  haveI : Finite (X ⧸ A) := Finite.of_surjective _ A.mkQ_surjective
  haveI : Finite (Y ⧸ B) := Finite.of_surjective _ B.mkQ_surjective
  haveI : Finite (Z ⧸ C) := Finite.of_surjective _ C.mkQ_surjective
  obtain ⟨f,g,h,eq⟩ := (LayerCriterion.criterion T A.mkQ B.mkQ C.mkQ A.mkQ_surjective
    B.mkQ_surjective C.mkQ_surjective).mpr e
  obtain ⟨l,cl,el⟩ := pay_quotient A f
  obtain ⟨m,cm,em⟩ := pay_quotient B g
  obtain ⟨n,cn,en⟩ := pay_quotient C h
  refine ⟨l,m,n,(add_le_add (add_le_add cl cm) cn).trans c,?_⟩
  intro x y z
  exact (eq x y z).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (el x y z) (em y z x)) (en z x y))

variable [Finite W] [IsAddCyclic W]

theorem from_box {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (hz : BoxZero T U V L) : Paid T (estimate (size U V L)) := pay (packed_box hz)

theorem weighted (T : Tri X Y Z W) : Paid T (estimate (5 * ar T)) := by
  obtain ⟨U,V,L,hz,c⟩ := zero_box T
  exact pay ((packed_box (show BoxZero T U V L from hz)).weaken
    (estimate_mono (size_nonneg U V L) c))

#print axioms pay
#print axioms from_box
#print axioms weighted

end
end LayerPacking
