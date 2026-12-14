import PolynomialSpectrum.Joint

/-! The top-degree action of scalar dilation is the ordinary d-th power. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {X A : Type} [AddCommGroup X] [AddCommGroup A] {P : X → A} {d : ℕ}

def times (X : Type) [AddCommGroup X] (t : ℕ) : X →+ X :=
  packHom (fun x => t • x) (fun _ _ => smul_add _ _ _)

lemma dilation (h : Poly (d+1) P) (t : ℕ) :
    Poly d (fun x => P (t • x) - t^(d+1) • P x) := by
  induction d generalizing P with
  | zero =>
    obtain ⟨φ,hφ⟩ := affine_of_poly h
    rw [Poly]
    intro x y
    rw [hφ (t • x),hφ (t • y),hφ x,hφ y,map_nsmul,map_nsmul,pow_one,
      smul_add,smul_add]
    abel
  | succ d ih =>
    apply poly_succ.mpr
    intro a
    let g := diff P a
    have hg : Poly (d+1) g := poly_succ.mp h a
    have hs (u : ℕ) : Poly d (fun x =>
        P (t • x + u • a) - P (t • x) - u • (t^(d+1) • g x)) := by
      induction u with
      | zero =>
        simp only [zero_smul,add_zero,sub_self]
        exact poly_const _ _
      | succ u hu =>
        have hh := (poly_succ.mp hg (u • a)).pull (times X t)
        convert hu.add (hh.add (ih hg)) using 1
        funext x
        simp only [succ_nsmul,←add_assoc (t • x) (u • a) a]
        change P (t • x + u • a + a) - P (t • x) - (u • (t^(d+1) • g x) + t^(d+1) • g x) =
          P (t • x + u • a) - P (t • x) - u • (t^(d+1) • g x) +
            ((g (t • x + u • a) - g (t • x)) + (g (t • x) - t^(d+1) • g x))
        unfold g diff
        abel
    convert hs t using 1
    funext x
    simp only [g,diff,smul_add,pow_succ' t (d+1),mul_smul,smul_sub]
    abel

end PolynomialSpectrum
