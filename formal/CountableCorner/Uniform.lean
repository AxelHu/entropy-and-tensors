import CountableCorner.Enumeration
import CountableCorner.Point

/-! A single clopen neighbourhood clears any countable linear system
that vanishes at a P-point. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

lemma Off.mul (hm : m.IsPrime) {a b : R} (u : Off m a) (v : Off m b) : Off m (a*b) :=
  ⟨hm.mul_notMem u.1 v.1,by rw [mul_mul_mul_comm,u.2,v.2]⟩

lemma PPoint.uniform (n : PPoint m) (h : Axis m p)
    {K : Submodule R A} (g : CG K) (L : Submodule R A)
    (d : ∀ x ∈ K, ∃ s ∉ m, s • x ∈ L) :
    ∃ e, Off m e ∧ ∀ x ∈ K, e • x ∈ L := by
  obtain ⟨c,rfl⟩ := g
  choose s ns l using fun i => d (c i) (subset_span (Set.mem_range_self i))
  choose v hv t using fun i => patch h.powers h.prime (ns i)
  obtain ⟨e,u,w⟩ := n v hv
  refine ⟨e,u,?_⟩
  have le : span R (Set.range c) ≤ L.comap (e • LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change e • c i ∈ L
    obtain ⟨b,hb⟩ := t i
    rw [←w i,hb,mul_comm,mul_smul,mul_comm,mul_smul]
    exact smul_mem _ _ (smul_mem _ _ (l i))
  exact fun _ hx => le hx

def powers (p : R) (n : ℕ → ℕ) : Submodule R (Seq R) where
  carrier := {c | ∀ i, p^n i ∣ c i}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun a b i => dvd_add (a i) (b i)
  smul_mem' := fun r _ a i => dvd_mul_of_dvd_right (a i) r

lemma powers_cg (p : R) (n : ℕ → ℕ) : CG (powers p n) := by
  let c := fun i => Finsupp.single i (p^n i)
  refine ⟨c,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩ j
    by_cases h : i = j
    · subst j; simp [c]
    simp [c,h]
  intro x hx
  rw [←Finsupp.sum_single x]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨a,t⟩ := hx i
  rw [t,mul_comm,←smul_eq_mul,←Finsupp.smul_single]
  exact smul_mem _ _ (subset_span (Set.mem_range_self i))

lemma clears {n : ℕ → ℕ} (hm : m.IsPrime) {x : Seq R}
    (k : ∀ i, Div m (p^n i) (x i)) : ∃ s ∉ m, s • x ∈ powers p n := by
  choose a na t using k
  refine ⟨∏ i ∈ x.support, a i,?_,?_⟩
  · have q (s : Finset ℕ) : ∏ i ∈ s, a i ∉ m := by
      induction s using Finset.induction_on with
      | empty => rw [prod_empty];exact hm.one_notMem
      | @insert i s h ih => rw [prod_insert h];exact hm.mul_notMem (na i) ih
    exact q _
  intro i
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases u : i ∈ x.support
  · exact dvd_trans (t i) (mul_dvd_mul_right (Finset.dvd_prod_of_mem a u) _)
  rw [Finsupp.notMem_support_iff.mp u,mul_zero];exact dvd_zero _

end
end CountableCorner
