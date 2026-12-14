import LayerCriterion.Assembly

/-! Uniform diagonalization of an arbitrarily large relation submodule. -/
namespace LayerCriterion.Profile
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {ι : Type*} [DecidableEq ι]
variable {S : Finset ι} {U : Submodule R (ι → R)} {i : ι}

lemma frame (hm : m.IsPrime) (h : Resolves m) (S : Finset ι)
    (U : Submodule R (ι → R)) (onS : ∀ x ∈ U, Supported S x) : Nonempty (Frame m S U) := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨i,hi,c,nc,first⟩ :=
        (rank_ideal hm h (fun i => U.map (LinearMap.proj i)) S e).1
      obtain ⟨d⟩ := ih _ (erase_ssubset hi) _ (freeze_on onS i)
      obtain ⟨w,ws,⟨k,hk,nk⟩,hit⟩ := assembled hm h hi onS d
      refine join hm hk (c • w) ?_ ?_ ?_ (Classical.choice
        (ih _ (erase_ssubset hk) _ (freeze_on onS k)))
      · intro j hj
        rw [Pi.smul_apply,ws _ hj,smul_zero]
      · exact hm.mul_notMem nc nk
      intro u hu
      obtain ⟨x,hx,e⟩ := first k hk (u k) (mem_map_of_mem hu)
      rw [smul_comm,← mul_smul,← e]
      exact hit x hx
    · have s := not_nonempty_iff_eq_empty.mp e
      rw [s];exact base_frame hm U

lemma primitive (hm : m.IsPrime) (h : Resolves m) (S : Finset ι) (ne : S.Nonempty)
    (U : Submodule R (ι → R)) (onS : ∀ u ∈ U, Supported S u) :
    ∃ l : (ι → R) →ₗ[R] R, (∃ x, Supported S x ∧ l x ∉ m) ∧
      ∀ x ∈ U, ∀ w, Supported S w → l x • w ∈ U := by
  obtain ⟨d⟩ := frame hm h S U onS
  obtain ⟨i,hi,c,nc,k⟩ := (rank_ideal hm h (fun j => U.map (d.l j)) S ne).2
  refine ⟨(c*d.t) • d.l i,⟨d.v i,d.onS _ hi,?_⟩,?_⟩
  · rw [LinearMap.smul_apply,d.base i hi i hi,if_pos rfl,smul_eq_mul]
    exact hm.mul_notMem (hm.mul_notMem nc d.good) d.good
  intro x hx w hw
  rw [LinearMap.smul_apply,smul_eq_mul,mul_right_comm,mul_smul,d.resolve _ hw,Finset.smul_sum]
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨u,hu,e⟩ := k j hj (d.l i x) (mem_map_of_mem hx)
  rw [← e,smul_comm]
  exact U.smul_mem _ (d.adapt _ hj _ hu)

#print axioms primitive

end
end LayerCriterion.Profile
