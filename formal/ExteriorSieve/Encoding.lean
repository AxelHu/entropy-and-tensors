import ExteriorSieve.Diagonal

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι]

abbrev Atom (ι K W : Type) [Field K] [AddCommGroup W] [Module K W] :=
  ι × Dual K W × Dual K W

def elementary (a : Atom ι K W) (i : ι) : Bil K W :=
  if a.1 = i then a.2.1.smulRight a.2.2 else 0

def decode {d : ℕ} (a : Fin d → Atom ι K W) (i : ι) := ∑ j, elementary (a j) i

lemma encode [FiniteDimensional K W] (F : ι → Bil K W) :
    ∃ a : Fin (weight F) → Atom ι K W, decode a = F := by
  let B := fun i => @finBasis K ↥(F i).range _ _ _ _ (Module.Free.of_divisionRing K ↥(F i).range) (by infer_instance)
  let I := Σ i, Fin (finrank K (F i).range)
  have eq : Fintype.card I = weight F := by simp [I,weight,Fintype.card_sigma]
  let e := (Fintype.equivFinOfCardEq eq).symm
  let c : I → Atom ι K W := fun t => ⟨t.1, ((B t.1).coord t.2).comp (F t.1).rangeRestrict,
    (B t.1 t.2).val⟩
  refine ⟨c ∘ e, ?_⟩
  funext i
  change (∑ j, (fun x : I => elementary (c x) i) (e j)) = _
  rw [e.sum_comp (fun x : I => elementary (c x) i),Fintype.sum_sigma,sum_eq_single i]
  · apply LinearMap.ext
    intro y
    have z := congrArg (F i).range.subtype ((B i).sum_repr ((F i).rangeRestrict y))
    rw [map_sum] at z
    simpa [elementary,c,LinearMap.sum_apply,Basis.coord_apply] using z
  · intro j _ ji
    simp [elementary,c,ji]
  · simp

instance finite_map [Finite K] [Finite V] [Finite W] : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) (fun _ _ e => LinearMap.ext (congrFun e))

lemma weight_count [FiniteDimensional K W] [Finite W] [Finite K] (d : ℕ) :
    Nat.card {F : ι → Bil K W // weight F = d} ≤
    (Nat.card ι * Nat.card K ^ (2 * finrank K W)) ^ d := by
  have h (F : {F : ι → Bil K W // weight F = d}) :
      ∃ a : Fin d → Atom ι K W, decode a = F.val := by
    have e := encode F.val
    rwa [F.property] at e
  choose a ha using h
  have inj : Injective a := fun x y e =>
    Subtype.ext ((ha x).symm.trans ((congrArg decode e).trans (ha y)))
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_fun,Nat.card_fin,Nat.card_prod,Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := K) (V := Dual K W),Subspace.dual_finrank_eq,
    ←pow_add,two_mul]

end ExteriorSieve
end
