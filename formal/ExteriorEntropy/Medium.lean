import ExteriorEntropy.Size

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V] {X : Finset (Dual K V)}

lemma one_site (hs : uniform s r) (hr : 1 < r)
    (hx : ∀ x ∈ X, usable s x) (k : ℕ) :
    largeLinks X s k ((r-1).choose (k+1)) r := by
  intro x h
  obtain ⟨h0,⟨H,hH⟩,_⟩ := hx _ h
  obtain ⟨hu,he⟩ := mem_filter.mp hH
  have hi : ({H} : Finset (Submodule K V)) ⊆ s := singleton_subset_iff.mpr hu
  have hw : width ({H} : Finset (Submodule K V)) = r := by
    simpa [width,common] using hs _ hu
  have hh : ∀ Y ∈ ({H} : Finset (Submodule K V)), Y ≤ x.ker := by simpa
  refine ⟨h0,{H},hi,singleton_nonempty H,hw.le,hh,?_⟩
  simpa using link_cost (s := {H}) (fun _ hy => hs _ (hi hy)) hr
    (point_cod h0) hh (a := 1) (by rw [hw,one_mul];omega) k

variable [Finite K]

/-- A large link can certify its cost inside a small space, even though
the entire star need not be contained in any such space. -/
lemma medium (hs : uniform s r) (hr : 1 < r)
    (hx : ∀ x ∈ X, usable s x)
    (hl : ∀ x ∈ X, Nat.card K ^ (a*(r-1)*r+r) < (through s x).card) (k : ℕ) :
    largeLinks X s k (a*(r-1).choose (k+1)) ((a+1)*r) := by
  intro x h
  have hu : uniform (through s x) r := fun H h => hs _ (mem_filter.mp h).1
  obtain ⟨t,ht,hn,hl',hb⟩ := truncate_width hu (large_width hu (hl _ h))
  have hh : ∀ Y ∈ t, Y ≤ x.ker := fun Y hY => (mem_filter.mp (ht hY)).2
  refine ⟨(hx _ h).1,t,ht.trans (filter_subset ..),hn,?_,hh,
    link_cost (fun _ h => hu _ (ht h)) hr (point_cod (hx _ h).1) hh hl' k⟩
  rw [Nat.succ_mul]
  exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)

end ExteriorEntropy
end
