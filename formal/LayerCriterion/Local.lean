import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Local comparability, written with denominators cleared. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

/-- In the localization at m, every pair of elements is comparable
under divisibility. -/
def ChainAt (m : Ideal R) : Prop :=
  ∀ a b : R, (∃ s ∉ m, a ∣ s*b) ∨ (∃ s ∉ m, b ∣ s*a)

/-- The arithmetical ring condition. -/
def Arithmetic (R : Type*) [CommRing R] : Prop :=
  ∀ m : Ideal R, m.IsMaximal → ChainAt m

lemma least_entry (hm : m.IsPrime) (h : ChainAt m) (S : Finset R) (ne : S.Nonempty) :
    ∃ a ∈ S, ∃ s ∉ m, ∀ b ∈ S, a ∣ s * b := by
  classical
  haveI := hm
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert b S _ ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha,s,ns,rel⟩ := ih hs
      rcases h a b with ⟨t,nt,d⟩ | ⟨t,nt,d⟩
      · refine ⟨a,mem_insert_of_mem ha,s*t,hm.mul_notMem ns nt,fun x hx => ?_⟩
        rw [mul_assoc]
        rcases mem_insert.mp hx with rfl|u
        · exact dvd_mul_of_dvd_right d _
        · rw [mul_left_comm];exact dvd_mul_of_dvd_right (rel _ u) _
      · refine ⟨b,mem_insert_self ..,t*s,hm.mul_notMem nt ns,fun x hx => ?_⟩
        rcases mem_insert.mp hx with rfl|u
        · exact dvd_mul_left _ _
        obtain ⟨z,hz⟩ := rel _ u
        rw [mul_assoc,hz,← mul_assoc]
        exact dvd_mul_of_dvd_left d _
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨b,by simp,1,Ideal.one_notMem _,by simp⟩

variable {ι : Type*}
def Supported (S : Finset ι) (x : ι → R) : Prop := ∀ i ∉ S, x i = 0

lemma select_entry (hm : m.IsPrime) (h : ChainAt m)
    (S : Finset ι) (ne : S.Nonempty) (U : Submodule R (ι → R)) (fg : U.FG)
    (onS : ∀ u ∈ U, Supported S u) :
    ∃ u ∈ U, ∃ i ∈ S, ∃ s ∉ m, ∀ x ∈ U, ∀ j, u i ∣ s * x j := by
  classical
  obtain ⟨T,hT⟩ := fg
  let V := insert 0 T
  let W := (V ×ˢ S).image (fun z => z.1 z.2)
  have vn : V.Nonempty := ⟨0,mem_insert_self ..⟩
  obtain ⟨a,ha,s,ns,da⟩ := least_entry hm h W ((vn.product ne).image _)
  obtain ⟨⟨u,i⟩,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hu,hi⟩ := mem_product.mp hi
  have sub (v : ι → R) (hv : v ∈ T) : v ∈ U := hT ▸ (subset_span hv : v ∈ span R (T : Set _))
  refine ⟨u,?_,i,hi,s,ns,?_⟩
  · rcases mem_insert.mp hu with rfl|u'
    · exact U.zero_mem
    exact sub _ u'
  intro x hx j
  by_cases hj : j ∈ S
  · rw [← hT] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      exact da _ (mem_image.mpr ⟨(x,j),mem_product.mpr ⟨mem_insert_of_mem hx,hj⟩,rfl⟩)
    | zero => simp
    | add x y _ _ dx dy => rw [Pi.add_apply,mul_add]; exact dvd_add dx dy
    | smul r x _ dx =>
      rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
      exact dvd_mul_of_dvd_right dx _
  rw [onS _ hx j hj,mul_zero]
  exact dvd_zero _

end
end LayerCriterion
