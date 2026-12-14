import CountableCorner.Exact
import CountableCorner.BoundedBass
import CountableCorner.Comparable
import CountableCorner.FinitePoints

/-! A categorical test. Countable self-injectivity supplies patching;
density of endomorphisms with bounded image supplies all local rigidity. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
variable {A : Type u} [AddCommGroup A] [Module R A]

def Dense (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type u) [AddCommGroup A] [Module R A], CP R A →
    ∀ (L : Module.End R A) (s : Finset A),
    ∃ f : Module.End R A, Small f ∧ ∀ x ∈ s, f x = L x

lemma Small.add {f g : Module.End R A} (h : Small f) (k : Small g) : Small (f+g) := by
  classical
  obtain ⟨s,u⟩ := h
  obtain ⟨t,v⟩ := k
  refine ⟨s∪t,fun y => Submodule.add_mem _ ?_ ?_⟩
  · exact span_mono (by simpa only [coe_union] using
      (Set.subset_union_left (s := (s : Set A)) (t := (t : Set A)))) (u y)
  exact span_mono (by simpa only [coe_union] using
    (Set.subset_union_right (s := (s : Set A)) (t := (t : Set A)))) (v y)

lemma Small.pre {g : Module.End R A} (h : Small g) (f : Module.End R A) : Small (g.comp f) := by
  obtain ⟨s,u⟩ := h
  exact ⟨s,fun y => u (f y)⟩

lemma Approx.dense (h : Approx R) : Dense R := by
  classical
  intro A _ _ k L s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,⟨∅,fun _ => Submodule.zero_mem _⟩,by simp⟩
  | @insert x t _ ih =>
    obtain ⟨g,b,w⟩ := ih
    obtain ⟨q,u,v⟩ := h _ k (L x - g x)
    refine ⟨g+q.comp (L-g),b.add (u.pre _),fun y hy => ?_⟩
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply]
    rcases mem_insert.mp hy with rfl|hy
    · rw [v,add_sub_cancel]
    rw [w _ hy,sub_self,map_zero,add_zero]

lemma Dense.approx (h : Dense R) : Approx R := by
  intro A _ _ k x
  obtain ⟨f,u,v⟩ := h _ k LinearMap.id {x}
  exact ⟨f,u,v x (mem_singleton_self _)⟩

theorem approximation (R : Type u) [CommRing R] :
    Test R ℵ₀ ↔ CountablySelfInjective R ∧ Approx R := by
  refine ⟨fun h => ⟨baer_iff.mp (baer_of_test h),(local_data h).approx⟩,?_⟩
  rintro ⟨u,h⟩
  have b := baer_iff.mpr u
  have f := h.finite h.powers
  exact (countable R).mpr ⟨h.arithmetic,h.powers,fun m hm =>
    h.principal hm.isPrime (h.arithmetic m hm),b.paste,f,
    fun _ hm w => b.point h.powers f hm w⟩

theorem categorical (R : Type u) [CommRing R] :
    Test R ℵ₀ ↔ CountablySelfInjective R ∧ Dense R :=
  (approximation R).trans (and_congr_right (fun _ => ⟨Approx.dense,Dense.approx⟩))

#print axioms categorical
end
end CountableCorner
