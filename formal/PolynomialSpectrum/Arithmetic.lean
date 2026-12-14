import PolynomialSpectrum.Chart
import PolynomialSpectrum.Affine

/-! An exact finite uniform realization of each limiting law, retaining a common exponent. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {N d : ℕ} [NeZero N] {A X : Type} [AddCommGroup A] [Fintype A]
  [AddCommGroup X] [Fintype X] {μ : Law A}

abbrev Grid (N k : ℕ) := Fin k → ZMod N

omit [Fintype A] in
lemma affine_grid (ann : ∀ a : A, N • a = 0) {P : X → A} (hp : Poly 1 P) :
    ∃ (k : ℕ) (f : Grid N k → A), law f = law P := by
  obtain ⟨φ,h⟩ := affine_of_poly hp
  let g (a : φ.range) := a.val + P 0
  have ha (a : φ.range) : N • a = 0 := Subtype.ext (ann a.val)
  refine ⟨_,_,(law_pullback (Free.cover ha) (Free.cover_surjective ha) g).trans ?_⟩
  rw [←law_pullback φ.rangeRestrict φ.rangeRestrict_surjective g]
  exact congrArg law (funext fun x => (h x).symm)

theorem realize (ann : ∀ a : A, N • a = 0) (hμ : μ ∈ cloud (d+1) A) :
    ∃ (k : ℕ) (f : Grid N k → A), law f = μ := by
  induction d generalizing A with
  | zero =>
    rw [Nat.zero_add,cloud_one] at hμ
    obtain ⟨X,P,hp,rfl⟩ := hμ
    exact affine_grid ann hp
  | succ d ih =>
    obtain ⟨B,θ,ν,hB,hν,rfl⟩ := drop_degree ann hμ
    obtain ⟨k,f,rfl⟩ := ih hB hν
    exact ⟨k,θ ∘ f,(transport_law θ f).symm⟩

def atom (a : A) (μ : Law A) : ℂ :=
  ∑ χ, (AddChar.complexBasis A).repr (fun b => if b = a then 1 else 0) χ * μ χ

lemma atom_cont (a : A) : Continuous (atom a) :=
  continuous_finset_sum _ fun χ _ => continuous_const.mul (continuous_apply χ)

omit [AddCommGroup X] in
lemma atom_law (a : A) (P : X → A) :
    atom a (law P) = 𝔼 x, if P x = a then (1:ℂ) else 0 :=
  (eval_law P (fun b => if b = a then 1 else 0)).symm

theorem denominators (ann : ∀ a : A, N • a = 0) (hμ : μ ∈ cloud (d+1) A) :
    ∃ k : ℕ, ∀ a : A, ∃ m : ℕ, atom a μ = (m:ℂ) / N^k := by
  obtain ⟨k,f,rfl⟩ := realize ann hμ
  refine ⟨k,fun a => ⟨(Finset.univ.filter fun x => f x = a).card,?_⟩⟩
  rw [atom_law,Fintype.expect_eq_sum_div_card]
  simp [Grid,ZMod.card]

#print axioms realize
#print axioms denominators

end PolynomialSpectrum
