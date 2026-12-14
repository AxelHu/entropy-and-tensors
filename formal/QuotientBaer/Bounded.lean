import QuotientBaer.Directions
import QuotientBaer.Small

/-! The LayerCriterion elimination at a nonfield point. The hypothesis
on the current cokernel now propagates by countable presentations. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


open Finset
structure Exceptional (m : Ideal R) : Prop where
  p : m.IsPrime
  d : RegularPowers R
  w : PPoint m
  h : Profile.Test (Stalk.S p)

variable {A : Type u} [AddCommGroup A] [Module R A]

lemma direction (h : Exceptional m) (c : CP R A)
    (S : Finset A) (ne : S.Nonempty) (gen : span R (S : Set A) = ⊤) :
    ∃ (L : Lift R A) (v : A), v ∈ S ∧ ∃ s ∉ m, L.val v - s ∈ Module.annihilator R A := by
  classical
  let π : (S → R) →ₗ[R] A := Fintype.linearCombination R (fun i => i.val)
  have sur : Function.Surjective π := by
    apply LinearMap.range_eq_top.mp
    have r : Set.range (fun i : S => i.val) = (S : Set A) := by ext; simp
    unfold π
    rw [Fintype.range_linearCombination, r, gen]
  haveI : Nonempty (↥S) := ne.to_subtype
  obtain ⟨l,⟨z,nz⟩,full⟩ := Stalk.pivot h.d h.p h.w h.h π.ker (small_relations c π sur)
  have ann (x : S → R) (e : π x = 0) : l x ∈ Module.annihilator R A := by
    rw [Module.mem_annihilator]
    intro a
    obtain ⟨w,rfl⟩ := sur a
    rw [← map_smul]
    exact full x e w
  choose f hf using sur
  have add (x y : A) : l (f (x+y)) - (l (f x)+l (f y)) ∈ Module.annihilator R A := by
    rw [← map_add, ← map_sub];apply ann; simp [hf]
  have smul (a : R) (x : A) : l (f (a • x)) - a*l (f x) ∈ Module.annihilator R A := by
    rw [← smul_eq_mul, ← map_smul, ← map_sub];apply ann; simp [hf]
  let L : Lift R A := ⟨fun x => l (f x),add,smul⟩
  have ex : ∃ i : S, l (Pi.single i 1) ∉ m := by
    by_contra! a
    apply nz
    have e : z = ∑ i : S, z i • (Pi.single i 1 : S → R) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact m.smul_mem _ (a i)
  obtain ⟨i,hi⟩ := ex
  refine ⟨L,i.val,i.property,_,hi,?_⟩
  change l (f i.val) - _ ∈ _
  rw [← map_sub]
  apply ann
  rw [map_sub,hf]
  simp [π,Fintype.linearCombination_apply,Pi.single_apply]

variable {ι : Type} {D C : Type u} {W : Type*} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    [AddCommGroup W] [Module R W]
    {f : D →ₗ[R] C} {T : MultilinearMap R (fun _ : ι => D) W}

lemma Exceptional.eliminate [Fintype ι] (k : Exceptional m) (h : CP R C)
    (sur : Function.Surjective f) (hT : Layer (fun _ => f) T)
    (n : ℕ) (S : Finset C) (gen : span R (S : Set C) = ⊤) (card : S.card = n) :
    ∃ t ∉ m, t • T ∈ Slices W (fun _ => f) := by
  classical
  have hm := k.p
  haveI := hm
  induction n using Nat.strong_induction_on generalizing C T with
  | h n ih =>
    by_cases e : S.Nonempty
    · obtain ⟨L,a,ha,s,ns,good⟩ := direction k h S e gen
      obtain ⟨v,rfl⟩ := sur a
      obtain ⟨P,hP⟩ := substitute L s v hT univ
      have cut := cut_layer L s v hT good P hP
      obtain ⟨U,hU,gU⟩ := fewer gen ha
      let q := (R ∙ f v).mkQ
      have sur' : Function.Surjective q := (R ∙ f v).mkQ_surjective
      have h' := kill_one h (f v)
      obtain ⟨t,nt,tP⟩ := ih U.card (by rwa [← card]) (f := q.comp f)
        h' (sur'.comp sur) cut U gU rfl
      refine ⟨t*s^Fintype.card ι,hm.mul_notMem nt
        (m.primeCompl.pow_mem ns _),?_⟩
      have tp : t • P ∈ Slices W (fun _ => f) :=
        slices_le (g := fun _ => q.comp f) (by intro i x hx;rw [LinearMap.comp_apply,hx,map_zero]) tP
      have u := (Slices W (fun _ => f)).smul_mem t (telescope L s v hT univ P hP)
      rw [smul_sub] at u
      rw [mul_smul, ← sub_sub_cancel (t • P) (t • _)]
      exact sub_mem tp u
    · have zeroC (a : C) : a = 0 := by
        simp [Finset.not_nonempty_iff_eq_empty.mp e] at gen
        have z : a ∈ (⊥ : Submodule R C) := by rw [gen];exact mem_top
        simpa using z
      have z : T = 0 := by
        ext x
        simpa using hT 1 x (fun i => by rw [zeroC (f _),smul_zero])
      exact ⟨1,m.primeCompl.one_mem,by rw [z,smul_zero];exact zero_mem _⟩

end
end QuotientBaer
