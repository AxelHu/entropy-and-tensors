import SliceDescent.Independence

/-! In a field of infinite imperfection degree we can find p-independent
lists of every finite length. -/
namespace SliceDescent.Prime
open Finset ZeroSums
noncomputable section
variable {p r : ℕ} [Fact p.Prime]
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [CharP K p]

theorem free_list (hfin : ¬FiniteDimensional F K)
    (h : ∀ y : K, ∃ a : F, algebraMap F K a = y^p) (r : ℕ) :
    ∃ t : Fin r → K, Free F (weight (p:=p) t) := by
  induction r with
  | zero =>
    let f : Digits p 0 := 0
    refine ⟨0,?_⟩
    intro a ha
    rw [Fintype.sum_eq_single f] at ha
    · simp [weight] at ha
      funext x
      rw [Subsingleton.elim x f]
      exact ha
    · intro b hb
      exact (hb (Subsingleton.elim _ _)).elim
  | succ r ih =>
    obtain ⟨t,ht⟩ := ih
    let E := IntermediateField.adjoin F (Set.range t)
    have integral (x : K) : IsIntegral F x := by
      obtain ⟨a,ha⟩ := h x
      apply IsIntegral.of_pow (Fact.out : p.Prime).pos
      rw [← ha]
      exact isIntegral_algebraMap
    have hE : FiniteDimensional F E :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => integral x)
    have ex : ∃ y, y ∉ E := by
      by_contra! hall
      have eq : E = ⊤ := top_unique (fun x _ => hall x)
      rw [eq] at hE
      exact hfin (IntermediateField.topEquiv (F:=F) (E:=K)).toLinearEquiv.finiteDimensional
    obtain ⟨y,hy⟩ := ex
    obtain ⟨a,ha⟩ := h y
    have he : y ^ p ∈ E := ha ▸ E.algebraMap_mem a
    exact ⟨head y t,free_cons E t (fun i => IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
      ht y (new_powers E y hy he)⟩

abbrev Pows (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :=
  (frobenius K p).fieldRange

def digits (x : K) : Pows K p :=
  ⟨x^p,(frobenius K p).mem_fieldRange_self x⟩

theorem p_independent (h : ¬FiniteDimensional (Pows K p) K) (r : ℕ) :
    ∃ t : Fin r → K, Free (Pows K p) (weight (p:=p) t) :=
  free_list h (fun y : K => ⟨digits y,rfl⟩) r

end
end SliceDescent.Prime
