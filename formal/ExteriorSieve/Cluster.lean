import ExteriorSieve.Mobius

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} {s t : Finset ι} {f : Finset ι → ℝ} {i : ι}

variable {G : Finset ι → Prop}

lemma one_more (hi : i ∉ s) (ht : t ⊆ s)
    (h : ∀ u ⊆ s, G (insert i u) ↔ u ⊆ t) :
    stop G f (insert i s) = stop G f s + (f (insert i t) - f t) := by
  unfold stop
  rw [sum_powerset_insert hi]
  congr 1
  have e : ∑ u ∈ s.powerset, (if G (insert i u) then delta f (insert i u) else 0) =
      ∑ u ∈ s.powerset, if u ⊆ t then delta (fun a => f (insert i a) - f a) u else 0 := by
    apply sum_congr rfl
    intro u hu
    rw [delta_add (notMem_mono (mem_powerset.mp hu) hi)]
    simp only [h u (mem_powerset.mp hu)]
  have eq : (s.powerset.filter fun u => u ⊆ t) = t.powerset := by
    ext u
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right, fun b => ⟨b.trans ht,b⟩⟩
  rw [e,←sum_filter,eq]
  exact inversion (fun a => f (insert i a) - f a) t

/-- The exact signed correction on a single isolated cluster. -/
lemma cluster_stop (G : Finset ι → Prop) (f : Finset ι → ℝ) (s t : Finset ι)
    (hd : Disjoint s t) (h₀ : ∀ u ⊆ s, G u)
    (h : ∀ i ∈ t, ∀ u ⊆ s ∪ t, i ∉ u → (G (insert i u) ↔ u ⊆ s)) :
    stop G f (s ∪ t) = (∑ i ∈ t, f (insert i s)) - (t.card - 1 : ℝ)*f s := by
  induction t using Finset.induction_on with
  | empty => simp [stop_exact h₀]
  | @insert i t hi ih =>
    have hs : i ∉ s := fun z => disjoint_left.mp hd z (mem_insert_self _ _)
    have hi' : i ∉ s ∪ t := by simp [hi,hs]
    have sub : s ∪ t ⊆ s ∪ insert i t := union_subset_union (Subset.refl _) (subset_insert i t)
    have e := one_more (f := f) hi' (subset_union_left (s₁ := s) (s₂ := t))
      (fun u hu => h i (mem_insert_self _ _) u (hu.trans sub) (notMem_mono hu hi'))
    have g := ih (Disjoint.mono_right (subset_insert i t) hd)
      (fun j hj u hu => h j (mem_insert_of_mem hj) u (hu.trans sub))
    rw [show s ∪ insert i t = insert i (s ∪ t) by ext; simp,
      e,g,sum_insert hi,card_insert_of_notMem hi]
    push_cast
    ring

end ExteriorSieve
end
