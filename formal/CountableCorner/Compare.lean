import CountableCorner.Patchwork

/-! A good plane with separated axes gives a single scalar certificate
of comparability, and hence a separator. -/
namespace CountableCorner
open LayerCriterion Submodule
noncomputable section
variable {R S : Type*} [CommRing R] (x y : S → R)

def axes := span R (Set.range (fun i => (x i,(0:R))) ∪ Set.range (fun i => ((0:R),y i)))

def bounds : Ideal R where
  carrier := {r | ∀ i, r*x i ∈ Ideal.span (Set.range y)}
  zero_mem' := by intro i;simp
  add_mem' := by intro u v a b i;rw [add_mul];exact add_mem (a i) (b i)
  smul_mem' := by
    intro u v a i;rw [smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ (a i)

lemma axes_le : axes x y ≤ Submodule.prod (Ideal.span (Set.range x)) (Ideal.span (Set.range y)) := by
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨Ideal.subset_span (Set.mem_range_self i),Ideal.zero_mem _⟩
  exact ⟨Ideal.zero_mem _,Ideal.subset_span (Set.mem_range_self i)⟩

lemma compare_axes (h : GoodPlane (axes x y)) :
    ∃ r s : R, r+s=1 ∧ r ∈ bounds x y ∧ s ∈ bounds y x := by
  have k : bounds x y ⊔ bounds y x = ⊤ := by
    by_contra n
    obtain ⟨m,hm,t⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨u,l,d⟩ := h m hm
    rcases l with l|l
    · apply l
      apply le_sup_right.trans t
      intro i
      have q : ((0:R),y i) ∈ axes x y := subset_span (.inr (Set.mem_range_self i))
      rw [mul_comm]
      exact (axes_le x y (d _ q).2).1
    apply l
    apply le_sup_left.trans t
    intro i
    have q : (x i,(0:R)) ∈ axes x y := subset_span (.inl (Set.mem_range_self i))
    rw [mul_comm]
    exact (axes_le x y (d _ q).1).2
  obtain ⟨r,a,s,b,w⟩ := Submodule.mem_sup.mp
    (show (1:R) ∈ bounds x y ⊔ bounds y x by rw [k];trivial)
  exact ⟨r,s,w,a,b⟩

end
end CountableCorner
