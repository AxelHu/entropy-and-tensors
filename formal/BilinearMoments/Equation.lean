import BilinearMoments.Annihilator

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable [Fintype ι] (U : Option ι → Submodule K (Dual K V))

def withLast : (V →ₗ[K] (ι → K)) →ₗ[K] (Option ι → Dual K V) :=
  LinearMap.pi (fun i => Option.elim i (-lineSum) coord)

lemma withLast_inj :
    Injective (withLast (K:=K) (V:=V) (ι:=ι)) := by
  intro f g h
  apply LinearMap.ext
  intro v
  funext i
  exact congrArg (fun x : Option ι → Dual K V => x (some i) v) h

lemma withLast_map :
    (ordinary U).map withLast = family U ⊓ LinearMap.ker summation := by
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    constructor
    · intro i
      cases i with
      | none => exact (U none).neg_mem hf.1
      | some i => exact hf.2 i
    change summation (K:=K) (withLast f) = 0
    rw [addall,Fintype.sum_option]
    change -lineSum f + ∑ i, coord i f = 0
    rw [lineSum,LinearMap.sum_apply,neg_add_cancel]
  intro x hx
  have hh : summation (K:=K) x = 0 := hx.2
  rw [addall,Fintype.sum_option] at hh
  let f := LinearMap.pi (fun i => x (some i))
  have he : lineSum f = -x none := by
    rw [lineSum,LinearMap.sum_apply]
    exact eq_neg_of_add_eq_zero_right hh
  refine ⟨f,⟨by rw [he]; exact (U none).neg_mem (hx.1 none),fun i => hx.1 (some i)⟩,?_⟩
  funext i
  cases i with
  | none => change -lineSum f = x none; rw [he,neg_neg]
  | some i => rfl

variable [FiniteDimensional K V]

theorem ordinary_count (hr : ∀ i, finrank K (U i) = r) :
    finrank K (ordinary U) + finrank K ↥(⨆ i, U i) = (Fintype.card ι + 1)*r := by
  have hh := family_count U
  have he : finrank K ((ordinary U).map withLast) = finrank K (ordinary U) := by
    rw [←LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun x y h => Subtype.ext (withLast_inj h))
  rw [←withLast_map U,he] at hh
  simpa [hr] using hh

lemma ordinary_width (hr : ∀ i, finrank K (U i) = r) (P : Submodule K (ι → K)) :
    finrank K (slice (ordinary U) P) ≤ r * finrank K P :=
  pivot_bound _ _ fun i => (Submodule.finrank_mono (coord_image U i)).trans_eq (hr _)


end BilinearMoments
end
