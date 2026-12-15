import NullWindow.Slice
import FactorialThreshold.Trace

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

lemma cut_compl (ht : Disjoint S T) (hh : H ≤ S) :
    cut S (H ⊔ T) = cut S H := by
  apply le_antisymm _ (Submodule.comap_mono le_sup_left)
  intro x hx
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (show x.val ∈ H ⊔ T from hx)
  have hs : z ∈ S := by simpa using S.sub_mem (show y + z ∈ S by rw [he]; exact x.property) (hh hy)
  have hz0 := Submodule.disjoint_def.mp ht z hs hz
  change x.val ∈ H
  rw [←he,hz0,add_zero]
  exact hy

lemma restrict_lift (ht : IsCompl S T) (hh : H ≤ S) (k : ℕ) :
    (strip (H ⊔ T) (k+1)).map (pull S.subtype (k+1)) = strip (cut S H) (k+1) := by
  have htop : H ⊔ T ⊔ S = ⊤ := by
    rw [sup_assoc,ht.symm.sup_eq_top,sup_top_eq]
  rw [band_map_eq htop,cut_compl ht.disjoint hh]

variable [FiniteDimensional K V]

/-- Remove the component visible on S while retaining the prescribed first
slice in a direction x outside S. -/
lemma lift_slice (ht : IsCompl S T) (hh : H ≤ S) (hu : U ≤ T)
    {x : V} (hx : x ∈ T) (hn : x ∉ U) (k : ℕ) :
    strip (cut S H) (k+1) ≤
      (((strip H (k+2) ⊓ (pull S.subtype (k+2)).ker) ⊓ strip U (k+2)).map
        (probe (k+1) x)).map (pull S.subtype (k+1)) := by
  have hxu : x ∉ H ⊔ U := by
    intro h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    have hyT : y ∈ T := by simpa using T.sub_mem hx (hu hz)
    have hy0 := Submodule.disjoint_def.mp ht.disjoint y (hh hy) hyT
    exact hn (by simpa [hy0] using hz)
  intro f hf
  rw [←restrict_lift ht hh] at hf
  obtain ⟨g,hg,rfl⟩ := hf
  refine ⟨g,?_,rfl⟩
  have hle : axis (H ⊔ U) x ≤ H ⊔ T :=
    sup_le (sup_le_sup_left hu _) ((Submodule.span_singleton_le_iff_mem ..).mpr ((le_sup_right : T ≤ H ⊔ T) hx))
  have hm := below hle k hg
  rw [←probe_exact hxu] at hm
  obtain ⟨z,hz,rfl⟩ := hm
  have hzH : z ∈ strip H (k+2) := below le_sup_left (k+1) hz
  have hzU : z ∈ strip U (k+2) := below le_sup_right (k+1) hz
  have hrest := band_map S H (k+1) (show pull S.subtype (k+2) z ∈
    (strip H (k+2)).map (pull S.subtype (k+2)) from ⟨z,hzH,rfl⟩)
  rw [←restrict_lift ht hh] at hrest
  obtain ⟨v,hv,he⟩ := hrest
  have h0 : probe (K := K) (k+1) x v = 0 :=
    LinearMap.mem_ker.mp (in_strip.mp hv ((le_sup_right : T ≤ H ⊔ T) hx))
  refine ⟨z-v,⟨⟨Submodule.sub_mem _ hzH (below le_sup_left (k+1) hv),?_⟩,
    Submodule.sub_mem _ hzU (below (hu.trans le_sup_right) (k+1) hv)⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    change pull S.subtype (k+2) v = _ at he
    rw [map_sub,he,sub_self]
  · rw [map_sub,h0,sub_zero]


end ExteriorEntropy
end
