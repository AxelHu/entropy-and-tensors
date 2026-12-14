import QuotientBaer.Basics

/-! A separator on two ideals, via a projection modulo their intersection. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

lemma union_size {X : Type u} [AddCommGroup X] [Module R X]
    (k : ℵ₀ ≤ κ) {U V : Submodule R X} (a : Size U κ) (b : Size V κ) : Size (U ⊔ V) κ := by
  obtain ⟨s,u,rfl⟩ := a
  obtain ⟨t,v,rfl⟩ := b
  rw [←span_union]
  exact ⟨_,(mk_union_le _ _).trans ((add_le_add u v).trans (Cardinal.add_eq_self k).le),rfl⟩

lemma Solves.separate (h : Solves R κ) (k : ℵ₀ ≤ κ) (i : Size I κ) (j : Size J κ) :
    ∃ t : R, (∀ a ∈ I, t*a ∈ J) ∧ (∀ b ∈ J, (1-t)*b ∈ I) := by
  let u := LinearMap.inl R R R
  let f := (LinearMap.id : R →ₗ[R] R)
  let v := f.prod f
  let W := Submodule.map u I ⊔ Submodule.map v J
  have q : Size W κ := union_size k (image_size i u) (image_size j v)
  have c : Consistent (I ⊓ J) W := by
    intro z hz
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := mem_sup.mp hz
    intro m
    change x+y ∈ I ⊓ J at m
    change 0+y ∈ I ⊓ J
    rw [zero_add]
    exact ⟨by simpa using I.sub_mem m.1 hx,hy⟩
  obtain ⟨t,g⟩ := h _ _ q c
  refine ⟨t,?_,?_⟩
  · intro a ha
    have r := (g (u a) (mem_sup_left (show u a ∈ Submodule.map u I from ⟨a,ha,rfl⟩))).2
    change 0 - a*t ∈ J at r
    simpa only [zero_sub,neg_neg,mul_comm t] using J.neg_mem r
  intro b hb
  have r := (g (v b) (mem_sup_right (show v b ∈ Submodule.map v J from ⟨b,hb,rfl⟩))).1
  rw [sub_mul,one_mul,mul_comm t]
  exact r

lemma Solves.arithmetic (h : Solves R κ) (k : ℵ₀ ≤ κ) : Arithmetic R := by
  intro m hm x y
  obtain ⟨t,g,d⟩ := h.separate k
    (lower (size_of_countable _ (Set.countable_singleton x)) k)
    (lower (size_of_countable _ (Set.countable_singleton y)) k)
  by_cases v : t ∈ m
  · exact Or.inl ⟨1-t,minus hm.isPrime v,Ideal.mem_span_singleton.mp
      (d y (Ideal.subset_span (Set.mem_singleton _)))⟩
  exact Or.inr ⟨t,v,Ideal.mem_span_singleton.mp (g x (Ideal.subset_span (Set.mem_singleton _)))⟩

end
end QuotientBaer
