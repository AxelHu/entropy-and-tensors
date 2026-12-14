import PolynomialSpectrum.Split

/-! Finite marked affine restrictions and their parameter groups. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {X Y U V A : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup A]

abbrev Row (U V X Y : Type) [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup X] [AddCommGroup Y] := (X × (U →+ X)) × (V →+ Y)

def view (p : U × V) : Row U V X Y →+ X × Y :=
  packHom (fun z => (z.1.1 + z.1.2 p.1,z.2 p.2)) (by
    rintro ⟨⟨x,h⟩,k⟩ ⟨⟨y,f⟩,g⟩
    apply Prod.ext
    · change x+y + (h p.1+f p.1) = (x+h p.1) + (y+f p.1)
      abel
    · rfl)

def tab (F : X × Y → A) (s : Row U V X Y) (p : U × V) := F (view p s)

lemma Good.tabGood {F : X × Y → A} {d : ℕ} (h : Split d F) (U V : Type)
    [AddCommGroup U] [AddCommGroup V] :
    Split d (tab (U:=U) (V:=V) F) := by
  apply good_pi.mpr
  intro p
  apply h.pull
  intro s
  change (0 + 0,s.2 p.2) = ((0:X),s.2 p.2)
  rw [zero_add]

def Occurs (F : X × Y → A) (R : U × V → A) := ∃ s : Row U V X Y, tab F s = R

lemma Occurs.split {F : X × Y → A} {R : U × V → A} {d : ℕ}
    (h : Occurs F R) (hf : Split d F) : Split d R := by
  obtain ⟨s,rfl⟩ := h
  exact hf.restrict s.1.1 s.1.2 s.2

lemma Occurs.origin {F : X × Y → A} {R : U × V → A}
    (h : Occurs F R) (hf : ∀ x, F (x,0) = 0) : ∀ u, R (u,0) = 0 := by
  obtain ⟨s,rfl⟩ := h
  intro u
  change F (_,s.2 0) = 0
  rw [map_zero,hf]

omit [AddCommGroup A] in
lemma Occurs.pre {F : X × Y → A} {R : U × V → A} (h : Occurs F R)
    {U' V' : Type} [AddCommGroup U'] [AddCommGroup V']
    (a : U) (f : U' →+ U) (g : V' →+ V) :
    Occurs F (restrict R a f g) := by
  obtain ⟨s,rfl⟩ := h
  refine ⟨((s.1.1 + s.1.2 a,s.1.2.comp f),s.2.comp g),?_⟩
  funext p
  change F (s.1.1+s.1.2 a+s.1.2 (f p.1),s.2 (g p.2)) =
    F (s.1.1+s.1.2 (a+f p.1),s.2 (g p.2))
  rw [map_add,add_assoc]

scoped instance homFintype [Finite U] [Finite X] : Fintype (U →+ X) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : U →+ X => (f : U → X))
    DFunLike.coe_injective)

end PolynomialSpectrum
