import PowerCover.Relative
import PowerCover.Packing

/-! Fixed solvable quotient, abelian kernel, no subgroup gain in any section
obtained by taking products and subgroups, and the sharp asymptotic subset bound. -/
namespace PowerCover
open Axis
universe u

theorem sharp_quotient (A V : Type u) [Group A] [Finite A] [CommGroup V] [Finite V]
    {d : ℕ} (h : derivedSeries A d = ⊥) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (π : G →* A),
      Function.Surjective π ∧ Quiet π ∧ derivedSeries G (d+1) = ⊥ ∧
      (∀ (ι : Type) [Finite ι] (U : Subgroup (ι → G)), Trivial U) ∧
      ∃ (I J K : Type u) (_ : Finite I) (_ : Finite J) (_ : Finite K)
        (x : I → G) (y : J → G) (z : K → G), UniqueTriple x y z ∧
      Nat.card I * Nat.card J * Nat.card K * ((Nat.card V ^ 3) ^ Nat.card A * Nat.card A) =
      (Nat.card A * (Nat.card V * (Nat.card V - 1) ^ (Nat.card A - 1))) ^ 3 * Nat.card G := by
  classical
  have onto : Function.Surjective (proj (Block V) A) :=
    fun a => ⟨⟨1,a⟩,rfl⟩
  obtain ⟨G,_,_,s,f,len,laws,fonto,u⟩ := relative h _ onto (quiet A V)
  obtain ⟨x,y,z,hxyz⟩ := lift_sets f fonto (packing (A:=A) (V:=V))
  refine ⟨G,inferInstance,inferInstance,_,onto.comp fonto,u,len ▸ depth laws,
    fun ι _ U => hereditary laws ι U, Label A V × f.ker,Label A V,Label A V,
    inferInstance,inferInstance,inferInstance,x,y,z,hxyz,?_⟩
  rw [← count_room, lift_ratio f fonto,count_label]
  ring

end PowerCover
