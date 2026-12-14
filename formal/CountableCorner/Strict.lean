import CountableCorner.Complete

/-! Every product of fields passes the countable test. Already countably
many copies of a single field fail at the first uncountable cardinal. -/
namespace CountableCorner
open LayerCriterion Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R]

lemma regular_countable (h : ∀ x : R, ∃ a, x = x^2 * a) :
    Test R ℵ₀ ↔ Paste R := by
  refine ⟨fun t => (local_data t).patchable,fun w => (countable R).mpr ?_⟩
  have z (m : Ideal R) (hm : m.IsMaximal) : FieldAt m := by
    intro x hx
    obtain ⟨a,k⟩ := h x
    exact ⟨1-x*a,minus hm.isPrime (m.mul_mem_right _ hx),by
      rw [sub_mul,one_mul,mul_right_comm,←sq,←k,sub_self]⟩
  refine ⟨?_,?_,?_,w,?_,fun m hm g => (g (z m hm)).elim⟩
  · intro m hm a b
    by_cases u : a ∈ m
    · obtain ⟨s,ns,h⟩ := z m hm a u
      exact .inr ⟨s,ns,by rw [h];exact dvd_zero _⟩
    exact .inl ⟨a,u,dvd_mul_right _ _⟩
  · intro a
    obtain ⟨b,hb⟩ := h a
    exact ⟨1,b,by rw [pow_one];exact hb⟩
  · intro m hm
    refine ⟨0,m.zero_mem,fun x hx => ?_⟩
    obtain ⟨s,ns,h⟩ := z m hm x hx
    exact ⟨s,ns,by rw [h]⟩
  exact Set.finite_empty.subset fun m hm => (hm.2.1 (z m hm.1)).elim

theorem products (I : Type*) (K : Type*) [Field K] : Test (I → K) ℵ₀ := by
  classical
  apply (regular_countable (R := I → K) (fun x => ⟨fun i => (x i)⁻¹,?_⟩)).mpr
  · intro e q a
    have all (i : I) : ∃ x : K, ∀ n, e n i * x = e n i * a n i := by
      by_cases h : ∃ n, e n i ≠ 0
      · obtain ⟨n,u⟩ := h
        refine ⟨a n i,fun j => ?_⟩
        by_cases t : j = n
        · rw [t]
        have z : e j i * e n i = 0 := congrFun (q.disj j n t) i
        rw [(mul_eq_zero.mp z).resolve_right u,zero_mul,zero_mul]
      push Not at h
      exact ⟨0,by simp [h]⟩
    choose x hx using all
    exact ⟨x,fun n => funext fun i => hx i n⟩
  ext i
  change x i = x i ^ 2 * (x i)⁻¹
  by_cases h : x i = 0
  · simp [h]
  rw [sq,mul_assoc,mul_inv_cancel₀ h,mul_one]

theorem strict (K : Type*) [Field K] :
    Test (ℕ → K) ℵ₀ ∧ ¬Test (ℕ → K) ℵ₁ := by
  refine ⟨products _ _,fun u => ?_⟩
  let c (n i : ℕ) : K := if n ≤ i then 1 else 0
  have h : Chase.Shrinking c := by
    intro n m g
    refine ⟨c m,funext fun i => ?_⟩
    by_cases t : m ≤ i
    · simp [c,t,g.trans t]
    simp [c,t]
  obtain ⟨i,h⟩ := ((first_uncountable _).mp u).2 c h
  obtain ⟨w,hw⟩ := h (i+1)
  simpa [c] using congrFun hw i

#print axioms strict

end
end CountableCorner
