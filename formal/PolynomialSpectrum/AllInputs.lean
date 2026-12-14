import PolynomialSpectrum.BoundDomain
import PolynomialSpectrum.FiniteModel

/-! Mixed finite models without an input exponent hypothesis. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {A : Type} [AddCommGroup A] [Fintype A] {d : ℕ}

lemma reduce_split {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    {P : X × Y → A} (hp : Split d P) :
    ∃ (S T : Alphabet) (R : S.obj × T.obj → A),
      (∀ x : S.obj, (Fintype.card A)^d • x = 0) ∧
      (∀ y : T.obj, (Fintype.card A)^d • y = 0) ∧
      Split d R ∧ law R = law P ∧ ((∀ x, P (x,0) = 0) → ∀ x, R (x,0) = 0) := by
  let m := (Fintype.card A)^d
  letI : Fintype (reduced m X) := Fintype.ofFinite _
  letI : Fintype (reduced m Y) := Fintype.ofFinite _
  obtain ⟨R,hr,he⟩ := reduce_factor
    (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)) hp.poly
  refine ⟨{obj:=reduced m X},{obj:=reduced m Y},R,killed,killed,⟨hr,?_⟩,?_,?_⟩
  · have h (x : X × Y) : proj m X Y (vert X Y x) = vert _ _ (proj m X Y x) :=
      Prod.ext (map_zero (reduce m X)) rfl
    intro x y z
    obtain ⟨a,rfl⟩ := proj_onto m X Y x
    obtain ⟨b,rfl⟩ := proj_onto m X Y y
    obtain ⟨c,rfl⟩ := proj_onto m X Y z
    have he' (z : X × Y) : R (proj m X Y z) = P z := he z
    simp only [←h,←map_add,he',hp.flat]
  · rw [←law_pullback (proj m X Y) (proj_onto _ _ _) R]
    exact congrArg law (funext he)
  · intro h x
    obtain ⟨a,rfl⟩ := reduce_onto m X x
    have hh : R (reduce m X a,reduce m Y 0) = P (a,0) := he (a,0)
    rwa [map_zero,h] at hh

variable {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] {P : ∀ n, X n × Y n → A}

theorem all_inputs (hp : ∀ n, Split d (P n)) (u : Ultrafilter ℕ) :
    ∃ (S T : Alphabet) (R : S.obj × T.obj → A), Split d R ∧
      ((∀ᶠ n in u, ∀ x, P n (x,0) = 0) → ∀ x, R (x,0) = 0) ∧
      ∀ χ, Fits u P R χ := by
  choose X' Y' F hx hy hf he hz using fun n => reduce_split (hp n)
  obtain ⟨S,T,R,hr,hl⟩ := finite_model (X:=fun n => (X' n).obj)
    (Y:=fun n => (Y' n).obj) hx hy hf u
  obtain ⟨n,hn⟩ := hr.exists
  refine ⟨S,T,R,hn.split (hf n),?_,?_⟩
  · intro ha
    obtain ⟨m,hm,hm'⟩ := (hr.and ha).exists
    exact hm.origin (hz m hm')
  · intro χ
    exact (hl χ).congr' (Eventually.of_forall fun n => congrFun (he n) χ)

#print axioms all_inputs

end PolynomialSpectrum
