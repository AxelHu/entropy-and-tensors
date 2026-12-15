import ExteriorSieve.Freedom
import Mathlib.FieldTheory.Finiteness

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

def vanishing (W : Type) [AddCommGroup W] [Module K W] (A : Submodule K V) :=
  Nat.card { f : V →ₗ[K] W // A ≤ f.ker }

def vanishEquiv (W : Type) [AddCommGroup W] [Module K W] (A : Submodule K V) :
    { f : V →ₗ[K] W // A ≤ f.ker } ≃ ((V ⧸ A) →ₗ[K] W) where
  toFun f := A.liftQ f.val f.property
  invFun g := ⟨g.comp A.mkQ,by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero A).mpr hx,map_zero]⟩
  left_inv f := Subtype.ext (Submodule.liftQ_mkQ A _ _)
  right_inv g := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := A.mkQ_surjective x
    rfl

variable [FiniteDimensional K W] [FiniteDimensional K V]

lemma count_maps : Nat.card (V →ₗ[K] W) =
    Nat.card K ^ (finrank K V * finrank K W) := by
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_linearMap]

lemma count_zero (A : Submodule K V) :
    vanishing W A = Nat.card K ^ (cod A * finrank K W) := by
  unfold vanishing
  rw [Nat.card_congr (vanishEquiv W A),count_maps]
  rfl

lemma incidence (A : Submodule K V) :
    vanishing W A * Nat.card K ^ (finrank K A * finrank K W) =
      Nat.card (V →ₗ[K] W) := by
  rw [count_zero,count_maps,←pow_add,←add_mul,cod,A.finrank_quotient_add_finrank]

lemma extension (A B : Submodule K V) :
    vanishing W (A ⊔ B) * Nat.card K ^ (finrank K B * finrank K W) =
    vanishing W A * Nat.card K ^ (finrank K ↥(A ⊓ B) * finrank K W) := by
  have eq : cod (A ⊔ B) + finrank K B = cod A + finrank K ↥(A ⊓ B) := by
    unfold cod
    have := A.finrank_sup_add_finrank_inf_eq B
    have := A.finrank_quotient_add_finrank
    have := (A ⊔ B).finrank_quotient_add_finrank
    omega
  rw [count_zero,count_zero,←pow_add,←pow_add,←add_mul,←add_mul,eq]

variable {ι : Type} {s : Finset ι} {H : ι → Submodule K V}

lemma direct_count (hs : Free s H h) :
    vanishing W (total s H h) *
    Nat.card K ^ ((∑ i ∈ s, (cod (H i)).choose h) * finrank K W) =
    Nat.card (Alt K V h →ₗ[K] W) := by
  rw [←direct_rank hs]
  exact incidence _

lemma extension_count (hs : Free s H h) (Y : Submodule K V) :
    vanishing W (total s H (h+1) ⊔ strip Y (h+1)) *
      Nat.card K ^ ((cod Y).choose (h+1) * finrank K W) =
    vanishing W (total s H (h+1)) *
      Nat.card K ^ ((∑ i ∈ s, (cod (H i ⊔ Y)).choose (h+1)) * finrank K W) := by
  have hm : Free s (fun i => H i ⊔ Y) (h+1) :=
    (raise hs).mono (fun _ => narrower le_sup_left)
  have e := extension (W := W) (total s H (h+1)) (strip Y (h+1))
  rwa [localize hs,direct_rank hm,rank_strip] at e

omit [FiniteDimensional K V] [FiniteDimensional K W] in
lemma joint {A : ι → Submodule K V} (f : V →ₗ[K] W) :
    hull s A ≤ f.ker ↔ ∀ i ∈ s, A i ≤ f.ker :=
  ⟨fun h _ hi => (part_le hi).trans h, fun h => iSup_le fun i => iSup_le (h i)⟩

end ExteriorSieve
end
