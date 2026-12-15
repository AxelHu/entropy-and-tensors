import NullWindow.Spaces
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


abbrev Ordered (K V : Type) [Field K] [AddCommGroup V] [Module K V] (r : ℕ) :=
  {v : Fin r → V // LinearIndependent K v}

def forget (z : Σ L : Planes K V r, Ordered K L.val r) : Ordered K V r :=
    ⟨z.1.val.subtype ∘ z.2.val,z.2.property.map' _ (LinearMap.ker_eq_bot.mpr
      z.1.val.subtype_injective)⟩

variable [FiniteDimensional K V]

lemma recover (L : Planes K V r) (v : Ordered K L.val r) :
    Submodule.span K (Set.range (forget ⟨L,v⟩).val) = L.val := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    exact (v.val i).property
  rw [finrank_span_eq_card (forget ⟨L,v⟩).property,Fintype.card_fin,L.property]

lemma forget_bij : Bijective (forget (K := K) (V := V) (r := r)) := by
  constructor
  · rintro ⟨L,v⟩ ⟨M,w⟩ h
    have he : L = M := Subtype.ext (by rw [←recover L v,←recover M w,h])
    subst M
    have hf : v = w := Subtype.ext (funext fun i =>
      Subtype.ext (congrFun (congrArg Subtype.val h) i))
    rw [hf]
  · rintro ⟨v,hv⟩
    let L : Planes K V r := ⟨Submodule.span K (Set.range v),
      by rw [finrank_span_eq_card hv,Fintype.card_fin]⟩
    let w : Fin r → L.val := fun i => ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
    have hw : LinearIndependent K w := LinearIndependent.of_comp L.val.subtype hv
    exact ⟨⟨L,w,hw⟩,rfl⟩

def rolls (q n r : ℕ) : ℕ := ∏ i : Fin r, (q^n - q^i.val)

theorem grass_frames [Finite K] (hn : finrank K V = r+a) :
    Nat.card (Planes K V r) * rolls (Nat.card K) r r = rolls (Nat.card K) (r+a) r := by
  letI := Fintype.ofFinite K
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) := Finite.of_injective _ (SetLike.coe_injective :
    Injective (SetLike.coe : Submodule K V → Set V))
  letI := Fintype.ofFinite (Planes K V r)
  have h := Nat.card_congr (Equiv.ofBijective _ (forget_bij (K := K) (V := V) (r := r)))
  have ht (L : Planes K V r) : Nat.card (Ordered K L.val r) = rolls (Nat.card K) r r := by
    unfold Ordered rolls
    rw [card_linearIndependent (K := K) L.property.ge,L.property,Nat.card_eq_fintype_card]
  have hv : Nat.card (Ordered K V r) = rolls (Nat.card K) (r+a) r := by
    unfold Ordered rolls
    rw [card_linearIndependent (K := K) (k := r) (by omega),hn,Nat.card_eq_fintype_card]
  rw [Nat.card_sigma,hv] at h
  simp only [ht,sum_const,card_univ,smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card (α := Planes K V r)]
  exact h


end NullWindow
end
