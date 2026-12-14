import LayerCriterion.Symmetric
import LayerCriterion.Section

/-! It is enough to test a two-generator quotient in two equal slots.
The forward implications above hold in all finite arities. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

open PiTensorProduct Jordan
universe u

lemma incomparable {a b : R} (h : ¬((∃ s ∉ m, a ∣ s*b) ∨ (∃ s ∉ m, b ∣ s*a))) :
    Incomparable m a b :=
  ⟨fun s d => by by_contra n; exact h (.inl ⟨s,n,d⟩),
   fun s d => by by_contra n; exact h (.inr ⟨s,n,d⟩)⟩

lemma failed_kernel {a b : R} (hm : m.IsPrime) (h : Incomparable m a b) :
    (corner (side a b)).ker ≠ gates (side a b) := by
  intro e
  have z := killed a b
  rw [e] at z
  exact detected hm h ((layer_kernel _).mp (passes hm h) z)

lemma failed_slices {a b : R} (hm : m.IsPrime) (h : Incomparable m a b) :
    witness a b m ∉ Slices _ (side a b) := by
  intro e
  obtain ⟨d,hd⟩ := slices_factor _ e
  apply detected hm h
  rw [← hd,LinearMap.comp_apply,LinearMap.mem_ker.mp (killed a b),map_zero]

theorem kernel_classification (S : Type u) [CommRing S] :
    Arithmetic S ↔ ∀ a b : S, (corner (side a b)).ker = gates (side a b) := by
  constructor
  · intro h a b
    haveI := Jordan.finite a b
    exact arithmetical_kernel _ h (fun _ => (block a b).mkQ_surjective)
  · intro h n hn a b
    by_contra e
    exact failed_kernel hn.isPrime (incomparable e) (h a b)

theorem split_classification (S : Type u) [CommRing S] :
    Arithmetic S ↔ ∀ a b : S, SplitLayers (side a b) := by
  constructor
  · intro h a b
    haveI := Jordan.finite a b
    exact arithmetical_split _ h (fun _ => (block a b).mkQ_surjective)
  · intro h
    exact (kernel_classification S).mpr fun a b => kernel_of_split _ (h a b)

theorem layer_classification (S : Type u) [CommRing S] :
    Arithmetic S ↔ ∀ (a b : S) (n : Ideal S), n.IsMaximal →
      Layer (side a b) (witness a b n) → witness a b n ∈ Slices _ (side a b) := by
  constructor
  · intro h a b n _ e
    haveI := Jordan.finite a b
    exact (arithmetical_layer_criterion h _ (fun _ => (block a b).mkQ_surjective) _).mp e
  · intro h n hn a b
    by_contra e
    exact failed_slices hn.isPrime (incomparable e) (h a b n hn (passes hn.isPrime (incomparable e)))

#print axioms arithmetical_layer_criterion
#print axioms arithmetical_split
#print axioms arithmetical_kernel
#print axioms kernel_classification
#print axioms split_classification
#print axioms layer_classification

end
end LayerCriterion
