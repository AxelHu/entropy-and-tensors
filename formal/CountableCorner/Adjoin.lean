import CountableCorner.Longest

/-! Relative divisibility gives independent lifts, even at a nonisolated point. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

lemma Axis.enlarge (h : Axis m p) (q : thin m A)
    {H : Submodule R A} (hd : RelDiv H) (ne : H ≠ ⊤) :
    ∃ z : A, z ∉ H ∧ (∀ r : R, r • z ∈ H → r • z = 0) ∧ RelDiv (H ⊔ R ∙ z) := by
  obtain ⟨y,hy⟩ : ∃ y, y ∉ H := by
    by_contra! t
    exact ne (eq_top_iff.mpr fun x _ => t x)
  have ny : H.mkQ y ≠ 0 := by
    rw [ne_eq, mkQ_apply,Submodule.Quotient.mk_eq_zero];exact hy
  obtain ⟨n,k,x,g⟩ := h.longest (q.quotient H) ny
  obtain ⟨w,hw⟩ := H.mkQ_surjective x
  obtain ⟨b,hb,ab⟩ := hd (p^(n+1)) w (by rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,
    map_smul,k])
  let z := w-b
  have e : H.mkQ z = x := by
    have t : H.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    unfold z;rw [map_sub,hw,t,sub_zero]
  refine ⟨z,fun hz => g ?_,?_,?_⟩
  · rw [← e,mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hz,smul_zero]
  · intro r hr
    have t : r • x = 0 := by
      rw [←e,←map_smul,mkQ_apply,Submodule.Quotient.mk_eq_zero];exact hr
    obtain ⟨a,ha⟩ := q.scalar h.powers h.prime (h.ann (q.quotient H) g t)
    unfold z;rw [ha,smul_comm,smul_sub,ab,sub_self,smul_zero]
  intro r u hu
  obtain ⟨l,hl,v,hv,vl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hv
  have lk : H.mkQ l = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hl
  have rel : r • H.mkQ u = s • x := by
    rw [←map_smul,←vl,map_add,lk,zero_add,map_smul,e]
  obtain ⟨t,ht⟩ := h.rel (q.quotient H) g k r s _ rel
  have aux : r • (u-t • z) ∈ H := by
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply,map_smul,map_sub,map_smul,e,smul_sub,
      rel,ht,sub_self]
  obtain ⟨v,hv,ev⟩ := hd _ _ aux
  exact ⟨v+t • z,Submodule.mem_sup.mpr ⟨v,hv,_,mem_span_singleton.mpr ⟨t,rfl⟩,rfl⟩,
    by rw [smul_add,ev,smul_sub,sub_add_cancel]⟩

def Apart (R : Type u) [CommRing R] {A : Type u} [AddCommGroup A] [Module R A] (s : Set A) :=
  ∀ x ∈ s, ∀ r : R, r • x ∈ span R (s \ {x}) → r • x = 0

lemma Apart.put {s : Set A} (u : Apart R s) {z : A}
    (hz : ∀ r : R, r • z ∈ span R s → r • z = 0) :
    Apart R (insert z s) := by
  intro x hx r hr
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact hz _ (span_mono (by intro t ht;exact (Set.mem_insert_iff.mp ht.1).resolve_left ht.2) hr)
  have l : r • x ∈ R ∙ z ⊔ span R (s \ {x}) := by
    rw [←span_insert]
    exact span_mono (by
      intro t ht
      rcases Set.mem_insert_iff.mp ht.1 with a|a
      · exact Set.mem_insert_iff.mpr (.inl a)
      exact Set.mem_insert_iff.mpr (.inr ⟨a,ht.2⟩)) hr
  obtain ⟨y,hy,b,hb,d⟩ := Submodule.mem_sup.mp l
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
  have w : a • z ∈ span R s := by
    rw [eq_sub_of_add_eq d]
    exact sub_mem (smul_mem _ _ (subset_span h)) (span_mono Set.diff_subset hb)
  rw [hz _ w,zero_add] at d
  exact u _ h _ (d ▸ hb)

end
end CountableCorner
