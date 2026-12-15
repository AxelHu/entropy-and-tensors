import NilpotentSystems.Suspend
import NilpotentSystems.Fixed
import PolynomialSpectrum.Restrictions

/-! Every shear becomes one iterated commutator after adding dummy variables, at exactly the predicted cost. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum BiasSpectrum
open scoped Ordinal

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] [Fintype X] [Fintype A]
  {d D : ℕ} {P : X → A}

lemma integrate (n : ℕ) (hp : Poly d P) (he : n+d ≤ D) :
    ∃ (B : Alphabet) (π : B.obj →+ X), Function.Surjective π ∧
      (∀ b : X → ℝ, (𝔼 y, b (π y)) = 𝔼 x, b x) ∧
      ∃ h : Poly D (P ∘ π), teeth n (Motion.shear h) := by
  induction n generalizing X d with
  | zero =>
    exact ⟨{obj:=X},AddMonoidHom.id X,fun x => ⟨x,rfl⟩,fun _ => rfl,
      increase hp (by omega),trivial⟩
  | succ n ih =>
    obtain ⟨B,π,hi,hu,hq,ht⟩ := ih (suspended hp) (by omega)
    let ρ := (AddMonoidHom.fst X (A →+ A)).comp π
    have h : Poly D (P ∘ ρ) := increase (hp.pull ρ) (by omega)
    refine ⟨B,ρ,?_,?_,h,?_⟩
    · intro x
      obtain ⟨z,hz⟩ := hi (x,0)
      exact ⟨z,congrArg Prod.fst hz⟩
    · intro b
      change (𝔼 y, b (π y).1) = _
      convert hu (fun z => b z.1) using 1
      rw [prod_real];simp
    · obtain ⟨x,hx⟩ := hi (0,AddMonoidHom.id A)
      exact ⟨_,_,ht,Motion.recover hx hq h⟩

theorem fixed_lower (n c : ℕ) : actualMass c ⊆ restricted n (n+1+c) := by
  rintro _ ⟨X,A,P,hp,rfl⟩
  obtain ⟨B,π,_,hu,hq,ht⟩ := integrate n hp (D:=n+c) le_rfl
  letI : Fintype (Motion (n+c) B.obj A.obj) := Fintype.ofFinite _
  refine ⟨Motion (n+c) B.obj A.obj,B.obj × A.obj,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,Motion.shear hq,
    Motion.metabelian _ _ _,?_,ht,?_⟩
  · rw [show n+1+c=n+c+1 by omega]
    exact Motion.nilpotent _ _ _
  rw [Motion.shear_ratio]
  exact hu (fun x => if P x = 0 then 1 else 0)

theorem fixed_spectrum (n c : ℕ) :
    restricted n (n+1+c) = fixed (n+1) (n+1+c) ∧
      fixed (n+1) (n+1+c) = actualMass c :=
  ⟨Subset.antisymm (restricted_subset _ _) ((fixed_upper _ _).trans (fixed_lower _ _)),
   Subset.antisymm (fixed_upper _ _) ((fixed_lower _ _).trans (restricted_subset _ _))⟩

theorem fixed_last (n d : ℕ) :
    IsClosed (fixed (n+1) (n+1+(d+1))) ∧
    (∀ r ∈ fixed (n+1) (n+1+(d+1)), ∃ q : ℚ, (q:ℝ) = r) ∧
    stage (fixed (n+1) (n+1+(d+1))) (ω^(d:Rank)) = {0} := by
  rw [(fixed_spectrum n (d+1)).2]
  exact system_spectrum d

#print axioms fixed_spectrum
#print axioms fixed_last

end NilpotentSystems
