import CountableCorner.Projection

/-! On the regular piece, all overlap ideals against countably generated
submodules of a countably presented module are countably generated. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A : Type u} [AddCommGroup A] [Module R A]

def overlap (D : Submodule R A) (x : A) : Ideal R :=
  D.comap (LinearMap.toSpanSingleton R A x)

@[simp] lemma overlap_mem {D : Submodule R A} {x : A} {r : R} :
    r ∈ overlap D x ↔ r • x ∈ D := Iff.rfl

lemma CG.comap {D : Submodule R A} (h : CG D) (π : Seq R →ₗ[R] A)
    (p : Function.Surjective π) (k : CG π.ker) : CG (D.comap π) := by
  obtain ⟨c,rfl⟩ := h
  choose d hd using fun i => p (c i)
  have eq : (span R (Set.range d)).map π = span R (Set.range c) := by
    rw [map_span,←Set.range_comp,show π ∘ d = c from funext hd]
  rw [←eq,Submodule.comap_map_eq]
  exact (cg_span (Set.countable_range _)).sup k

namespace RegularOn
variable (h : RegularOn e)
include h

lemma cg_free {D : Submodule R (Seq R)} (d : CG D) (x : Seq R) :
    CG (overlap D (e • x)) := by
  classical
  obtain ⟨c,rfl⟩ := d
  let B := fun n => ((Finset.range n).image c : Finset (Seq R))
  let U := fun n => span R (B n : Set (Seq R))
  have inc : Monotone U := fun _ _ g => span_mono
    (Finset.coe_subset.mpr (Finset.image_subset_image (range_mono g)))
  have up : span R (Set.range c) = ⨆ n, U n := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_iSup_of_mem (p := U) (i+1)
        (subset_span (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self i))))
    refine iSup_le fun n => span_mono ?_
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact Set.mem_range_self _
  choose a ha using fun n => h.finite_ann x (B n)
  have eq : span R (Set.range a) = overlap (span R (Set.range c)) (e • x) := by
    rw [up]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      rw [SetLike.mem_coe,overlap_mem,←mul_smul,mul_comm]
      exact mem_iSup_of_mem (p := U) n ((ha n _).mpr dvd_rfl)
    intro r hr
    rw [overlap_mem,←mul_smul,mul_comm] at hr
    obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed U inc.directed_le).mp hr
    obtain ⟨t,rfl⟩ := (ha n r).mp hn
    rw [mul_comm]
    exact smul_mem _ t (subset_span (Set.mem_range_self n))
  rw [←eq]
  exact cg_span (Set.countable_range _)

lemma overlap_cg (p : CP R A) {D : Submodule R A} (d : CG D) (x : A) :
    CG (overlap D (e • x)) := by
  obtain ⟨π,s,k⟩ := p
  obtain ⟨v,rfl⟩ := s x
  have eq : overlap D (e • π v) = overlap (D.comap π) (e • v) := by
    ext a
    rw [overlap_mem,overlap_mem,mem_comap,map_smul,map_smul]
  rw [eq]
  exact h.cg_free (d.comap π s k) v

end RegularOn
end
end CountableCorner
