import LayerCriterion.Delete

/-! A primitive simultaneous annihilator test on two generators. -/
namespace LayerCriterion.Profile
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

def Hits (U : Submodule R (R × R)) (x : R × R) : Prop :=
  ∀ u ∈ U, u.1 • x ∈ U ∧ u.2 • x ∈ U

def Resolves (m : Ideal R) : Prop :=
  ∀ U : Submodule R (R × R), ∃ x : R × R, (x.1 ∉ m ∨ x.2 ∉ m) ∧ Hits U x

def Test (R : Type*) [CommRing R] : Prop :=
  ∀ m : Ideal R, m.IsMaximal → Resolves m

lemma compare (h : Resolves m) (I J : Ideal R) :
    (∃ s ∉ m, ∀ b ∈ J, s*b ∈ I) ∨ (∃ s ∉ m, ∀ a ∈ I, s*a ∈ J) := by
  obtain ⟨x,n,t⟩ := h (Submodule.prod I J)
  rcases n with n|n
  · refine Or.inl ⟨_,n,fun b hb => ?_⟩
    rw [mul_comm]
    exact (t (0,b) ⟨I.zero_mem,hb⟩).2.1
  · refine Or.inr ⟨_,n,fun a ha => ?_⟩
    rw [mul_comm]
    exact (t (a,0) ⟨ha,J.zero_mem⟩).1.2

lemma chain (h : Resolves m) : ChainAt m := by
  intro a b
  rcases compare h (Ideal.span {a}) (Ideal.span {b}) with ⟨s,ns,t⟩ | ⟨s,ns,t⟩
  · exact Or.inl ⟨s,ns,Ideal.mem_span_singleton.mp (t b (Ideal.mem_span_singleton.mpr dvd_rfl))⟩
  · exact Or.inr ⟨s,ns,Ideal.mem_span_singleton.mp (t a (Ideal.mem_span_singleton.mpr dvd_rfl))⟩

lemma arithmetic (h : Test R) : Arithmetic R := fun m hm => chain (h m hm)

end
end LayerCriterion.Profile
