import PolynomialSpectrum.Difference

/-! Random affine recovery with uniformly distributed individual queries. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


lemma prod_real {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.expect_product, Finset.univ_product_univ]

lemma cube (A : Type) [AddCommGroup A] (d : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (dec : (I → A) → A),
      ∀ (X : Type) [AddCommGroup X] [Fintype X] (V : X →+ X),
        ∃ (Y : Alphabet) (W : Y.obj →+ Y.obj) (L : I → (X × Y.obj →+ X)),
          (∀ i p, L i (V.prodMap W p) = V (L i p)) ∧
          (∀ (i : I) (x : X) (v : X → ℝ), (𝔼 y, v (L i (x,y))) = 𝔼 z, v z) ∧
          ∀ (f : X → A), Poly d f → ∀ (x : X) (y : Y.obj),
            dec (fun i => f (L i (x,y))) = f x := by
  induction d with
  | zero =>
    refine ⟨Unit,inferInstance,fun z => z (),?_⟩
    intro X _ _ V
    refine ⟨{obj:=X},V,fun _ => AddMonoidHom.snd X X,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro f hf x y
    rw [Poly] at hf
    exact hf y x
  | succ d ih =>
    obtain ⟨I,iI,dec,h⟩ := ih
    let D (z : Option (Bool × I) → A) :=
      z none - dec (fun i => z (some (true,i)) - z (some (false,i)))
    refine ⟨Option (Bool × I),inferInstance,D,?_⟩
    intro X _ _ V
    obtain ⟨Y,W,L,hW,hL,he⟩ := h X V
    let r : X × (X × Y.obj) →+ X × Y.obj :=
      packHom (fun w => (w.1,w.2.2)) (fun _ _ => rfl)
    let s : X × (X × Y.obj) →+ X := packHom (fun w => w.2.1) (fun _ _ => rfl)
    let L' : Option (Bool × I) → (X × (X × Y.obj) →+ X)
      | none => AddMonoidHom.fst _ _ + s
      | some (false,i) => (L i).comp r
      | some (true,i) => (L i).comp r + s
    refine ⟨{obj:=X × Y.obj},V.prodMap W,L',?_,?_,?_⟩
    · rintro (_|⟨(_|_),i⟩) ⟨x,a,y⟩
      · exact (map_add V x a).symm
      · exact hW i (x,y)
      · exact (congrArg (· + V a) (hW i (x,y))).trans (map_add V _ _).symm
    · rintro (_ | ⟨(_|_),i⟩) x v
      · change (𝔼 p : X × Y.obj, v (x + p.1)) = _
        rw [prod_real]
        simp only [Fintype.expect_const]
        exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      · change (𝔼 p : X × Y.obj, v (L i (x,p.2))) = _
        rw [prod_real]
        simp only [hL,Fintype.expect_const]
      · change (𝔼 p : X × Y.obj, v (L i (x,p.2)+p.1)) = _
        rw [prod_real,Finset.expect_comm]
        have hh (y : Y.obj) : (𝔼 a, v (L i (x,y)+a)) = 𝔼 z, v z :=
          Fintype.expect_equiv (Equiv.addLeft (L i (x,y))) _ _ fun _ => rfl
        simp only [hh,Fintype.expect_const]
    · rintro f hf x ⟨a,y⟩
      change f (x+a) - dec (fun i => diff f a (L i (x,y))) = _
      rw [he _ (poly_succ.mp hf a),diff,sub_sub_cancel]

end PolynomialSpectrum
