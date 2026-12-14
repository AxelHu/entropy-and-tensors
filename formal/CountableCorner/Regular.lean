import CountableCorner.Countable

/-! Finite projections on a regular clopen patch. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

structure RegularOn (e : R) : Prop where
  square : e*e=e
  div : ∀ a : R, ∃ s, e*a=a*s*(e*a)

lemma regular_off (e : R) (ee : e*e=e)
    (t : ∀ m : Ideal R, m.IsMaximal → e ∉ m → FieldAt m) : RegularOn e := by
  refine ⟨ee,fun a => ?_⟩
  let J := Ideal.span ({a*(e*a)} : Set R)
  let K := Submodule.comap (LinearMap.toSpanSingleton R R (e*a)) J
  have v : K = ⊤ := by
    by_contra n
    obtain ⟨m,hm,u⟩ := Ideal.exists_le_maximal K n
    by_cases h : e ∈ m
    · apply minus hm.isPrime h
      apply u
      change (1-e)*(e*a) ∈ J
      rw [←mul_assoc,sub_mul,one_mul,ee,sub_self,zero_mul]
      exact J.zero_mem
    have am : a ∈ m := u (show a*(e*a) ∈ J from Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨s,hs,d⟩ := t m hm h _ am
    apply hs
    apply u
    change s * (e*a) ∈ J
    rw [mul_left_comm,d,mul_zero]
    exact J.zero_mem
  have w : (1:R) ∈ K := by rw [v];trivial
  change (1:R)*(e*a) ∈ J at w
  rw [one_mul] at w
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp w
  exact ⟨s,by rw [mul_right_comm,← hs]⟩

namespace RegularOn
variable (h : RegularOn e)
include h

lemma support (x : Seq R) (s : Finset ℕ) :
    ∃ L : Seq R →ₗ[R] R, ∀ i ∈ s, L x * (e*x i) = e*x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨L,hl⟩ := ih
    obtain ⟨b,hb⟩ := h.div (x i)
    refine ⟨L + ((1 - L x)*b) • (Finsupp.lapply i),?_⟩
    intro j hj
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Finsupp.lapply_apply,smul_eq_mul]
    rw [add_mul,mul_assoc (1-L x),mul_assoc (1-L x)]
    rcases mem_insert.mp hj with rfl|u
    · rw [mul_comm b,←hb,sub_mul,one_mul,add_sub_cancel]
    have k : (1-L x)*(e*x j) = 0 := by rw [sub_mul,one_mul,hl j u,sub_self]
    rw [hl j u,mul_left_comm _ (b*x i),k,mul_zero,add_zero]

lemma compress (x : Seq R) (ex : e • x = x) :
    ∃ L : Seq R →ₗ[R] R, L x • x = x := by
  obtain ⟨L,t⟩ := h.support x x.support
  refine ⟨L,?_⟩
  ext i
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases g : i ∈ x.support
  · have v : e*x i = x i := DFunLike.congr_fun ex i
    simpa only [v] using t i g
  rw [Finsupp.notMem_support_iff.mp g,mul_zero]

end RegularOn
end
end CountableCorner
