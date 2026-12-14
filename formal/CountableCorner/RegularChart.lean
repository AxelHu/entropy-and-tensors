import CountableCorner.Chart
import CountableCorner.Successive

/-! Direct-sum coordinates on the regular part. No coherence of ideals or
finite presentation of the individual cyclics is required. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A : Type u} [AddCommGroup A] [Module R A]

lemma diag_of_select {v : ℕ → A} (D : ℕ → A →ₗ[R] A)
    (s : ∀ i, D i (v i) = v i) (t : ∀ i j, i ≠ j → D i (v j) = 0)
    {c : Seq R} (h : Finsupp.linearCombination R v c = 0) (i : ℕ) : c i • v i = 0 := by
  have eq := congrArg (D i) h
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_zero,Finset.sum_eq_single i] at eq
  · rwa [map_smul,s] at eq
  · intro j _ n;rw [map_smul,t _ _ (Ne.symm n),smul_zero]
  intro n;rw [Finsupp.notMem_support_iff.mp n,zero_smul,map_zero]

namespace RegularOn
variable (h : RegularOn e) (k : Paste R)
include h k

lemma chart (p : CP R A) : ∃ v : ℕ → A, Chart e v := by
  obtain ⟨c,hc⟩ := p.cg
  obtain ⟨P,base,kill,g⟩ := h.system k p c
  let v i := (P i).L (c i)
  let D i := (P i).L - (P (i+1)).L
  have l (i j : ℕ) (ij : i ≤ j) (x : A) :
      (P i).L ((P j).L x) = (P j).L x := by
    induction j,ij using Nat.le_induction generalizing x with
    | base => exact (P i).idem _
    | succ j _ ih => simpa only [(g j x).1] using ih ((P (j+1)).L x)
  have r (i j : ℕ) (ij : i < j) : (P j).L (v i) = 0 := by
    induction j,ij using Nat.le_induction with
    | base => exact kill i
    | succ j _ ih => rw [←(g j (v i)).2.1,ih,map_zero]
  have sp (i : ℕ) (y : A) : e • y - (P i).L y ∈ span R (Set.range v) := by
    induction i with
    | zero => rw [base,LinearMap.smul_apply,LinearMap.id_apply,sub_self];exact zero_mem _
    | succ i ih =>
      rw [←sub_add_sub_cancel _ ((P i).L y)]
      exact add_mem ih ((span_singleton_le_iff_mem (v i) _).mpr
        (subset_span (Set.mem_range_self i)) (g i y).2.2)
  refine ⟨v,fun i => (P i).fixed _,?_,?_⟩
  · have w : span R (Set.range c) ≤ (span R (Set.range v)).comap (e • LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change e • c i ∈ span R (Set.range v)
      have q : (P (i+1)).L (c i) = 0 := (g i (c i)).2.1.symm.trans (kill i)
      simpa only [q,sub_zero] using sp (i+1) (c i)
    exact fun x => w (by rw [hc];trivial)
  intro a ha
  apply diag_of_select D _ _ ha
  · intro i
    unfold D v
    rw [LinearMap.sub_apply,(P i).idem,kill,sub_zero]
  intro i j n
  unfold D
  rw [LinearMap.sub_apply]
  rcases lt_or_gt_of_ne n with ij|ji
  · unfold v;rw [l _ _ ij.le,l _ _ (show i+1 ≤ j from ij),sub_self]
  rw [r j _ ji,r j _ (by omega),sub_self]

lemma atlas {X : Type u} [AddCommGroup X] [Module R X] {f : X →ₗ[R] A}
    (p : CP R A) (sf : Function.Surjective f) : Nonempty (Atlas (e • f)) := by
  obtain ⟨v,b⟩ := h.chart k p
  exact b.atlas (fun j l => h.compare k p (b.supported l) (b.supported j)) sf

end RegularOn
end
end CountableCorner
