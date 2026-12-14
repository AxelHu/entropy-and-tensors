import CountableCorner.Endomorphisms

/-! Use one truncation bound for the entire range of an approximant. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
open Filter
variable {A : Type u} [AddCommGroup A] [Module R A]

lemma Small.bound {f : Module.End R A} (h : Small f) (D : ℕ → Submodule R A)
    (u : ∀ y, ∀ᶠ n in atTop, y ∈ D n) : ∀ᶠ n in atTop, ∀ y, f y ∈ D n := by
  obtain ⟨s,k⟩ := h
  have v : ∀ᶠ n in atTop, ∀ y ∈ s, y ∈ D n := by
    classical
    clear k
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      exact ((u a).and ih).mono fun n l y p => by
        rcases Finset.mem_insert.mp p with rfl|p
        · exact l.1
        exact l.2 y p
  exact v.mono fun n a y => (show span R (s : Set A) ≤ D n from Submodule.span_le.mpr (fun z hz => a z hz)) (k y)

def head (r : ℕ → Seq R) (n : ℕ) : Submodule R (Label r) where
  carrier := {x | ∃ c, q r c = x ∧ ∀ i ≥ n, c i = 0}
  zero_mem' := ⟨0,map_zero _,by simp⟩
  add_mem' := by
    rintro a b ⟨c,rfl,u⟩ ⟨d,rfl,v⟩
    exact ⟨c+d,map_add _ _ _,fun i hi => by rw [Finsupp.add_apply,u _ hi,v _ hi,zero_add]⟩
  smul_mem' := by
    rintro a b ⟨c,rfl,u⟩
    exact ⟨a • c,map_smul _ _ _,fun i hi => by rw [Finsupp.smul_apply,u _ hi,smul_zero]⟩

lemma within (r : ℕ → Seq R) (y : Label r) : ∀ᶠ n in atTop, y ∈ head r n := by
  obtain ⟨c,rfl⟩ := (rel r).mkQ_surjective y
  obtain ⟨m,b⟩ := c.support.finite_toSet.bddAbove
  refine (eventually_gt_atTop m).mono (fun n h => ⟨c,rfl,fun i l => ?_⟩)
  by_contra z
  exact (not_lt_of_ge (b (Finsupp.mem_support_iff.mpr z))) (lt_of_lt_of_le h l)

lemma Approx.row (h : Approx R) (r : ℕ → Seq R) :
    ∃ (f : Module.End R (Label r)) (n : ℕ), f (v r 0) = v r 0 ∧ ∀ y, f y ∈ head r n := by
  have a : CP R (Label r) := cp_quotient (free_size ℕ) (rel r) (size_range _ _)
  obtain ⟨f,k,d⟩ := h _ a (v r 0)
  obtain ⟨n,t⟩ := (k.bound _ (within r)).exists
  exact ⟨f,n,d,t⟩
end
end CountableCorner
