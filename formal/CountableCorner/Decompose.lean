import CountableCorner.Adjoin
import Mathlib.Order.Zorn

/-! A cyclic decomposition by directed union. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

lemma one_stage {s : Set (Set A)} (hs : s.Nonempty) (d : DirectedOn (· ≤ ·) s)
    (l : Set A → Set A) (u : Monotone l) (w : Set A) (v : ∀ y ∈ w, ∃ a ∈ s, y ∈ l a)
    {x : A} (hx : x ∈ span R w) : ∃ a ∈ s, x ∈ span R (l a) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,ha,k⟩ := v y hy
    exact ⟨a,ha,subset_span k⟩
  | zero =>
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,ha,zero_mem _⟩
  | add x y _ _ h k =>
    obtain ⟨a,ha,g⟩ := h
    obtain ⟨b,hb,j⟩ := k
    obtain ⟨c,hc,f,t⟩ := d a ha b hb
    exact ⟨c,hc,add_mem (span_mono (u f) g) (span_mono (u t) j)⟩
  | smul r y _ h =>
    obtain ⟨a,ha,g⟩ := h
    exact ⟨a,ha,smul_mem _ _ g⟩

lemma decomposition (h : Axis m p) (q : thin m A) :
    ∃ s : Set A, Apart R s ∧ span R s = ⊤ := by
  let B := {s : Set A | Apart R s ∧ RelDiv (span R s)}
  have chain (s : Set (Set A)) (hs : s ⊆ B) (c : IsChain (· ≤ ·) s)
      (i) (hi : i ∈ s) : ∃ ub ∈ B, ∀ t ∈ s, t ≤ ub := by
    refine ⟨⋃₀ s,⟨?_,?_⟩,fun t ht => Set.subset_sUnion_of_mem ht⟩
    · intro x hx r hr
      obtain ⟨a,ha,k⟩ := Set.mem_sUnion.mp hx
      obtain ⟨b,hb,l⟩ := one_stage ⟨i,hi⟩ c.directedOn (fun w => w \ {x})
        (fun _ _ f => Set.diff_subset_diff_left f) _ (fun y hy => by
          obtain ⟨t,ht,hyt⟩ := Set.mem_sUnion.mp hy.1
          exact ⟨t,ht,hyt,hy.2⟩) hr
      obtain ⟨z,hz,j,t⟩ := c.directedOn a ha b hb
      exact (hs hz).1 x (j k) r (span_mono (Set.diff_subset_diff_left t) l)
    intro r x hr
    obtain ⟨a,ha,k⟩ := one_stage ⟨i,hi⟩ c.directedOn id monotone_id _ (fun _ hy =>
      Set.mem_sUnion.mp hy) hr
    obtain ⟨y,hy,t⟩ := (hs ha).2 _ _ k
    exact ⟨y,span_mono (Set.subset_sUnion_of_mem ha) hy,t⟩
  have emp : (∅ : Set A) ∈ B := by
    refine ⟨by simp [Apart],?_⟩
    rw [span_empty]
    intro r y g
    exact ⟨0,zero_mem _,by rw [smul_zero]; exact (show r • y = 0 from g).symm⟩
  obtain ⟨s,_,m⟩ := zorn_le_nonempty₀ B chain ∅ emp
  obtain ⟨a,d⟩ := (show s ∈ B from m.1)
  refine ⟨s,a,?_⟩
  by_contra ne
  obtain ⟨z,nz,hz,v⟩ := h.enlarge q d ne
  have t : insert z s ∈ B := ⟨a.put hz,by rwa [span_insert,sup_comm]⟩
  exact nz (subset_span (m.2 t (Set.subset_insert _ _) (Set.mem_insert _ _)))

end
end CountableCorner
