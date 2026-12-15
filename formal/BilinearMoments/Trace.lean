import BilinearMoments.Chart

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve FactorialThreshold

namespace Chart
variable [Fintype ι] {D : Chart K V X ι} {F : Stack K V (Option ι)}


lemma full_top (h : F ∈ D.rel) (hf : D.tops F = 0) (i : Option ι) :
    pull D.L 2 (F i) = 0 := by
  have ht (j : ι) : pull D.L 2 (F (some j)) = 0 := congrFun hf j
  cases i with
  | some j => exact ht j
  | none =>
    apply ext2
    intro x y
    have hs := h.1 (D.L x) (D.L y)
    rw [Fintype.sum_option,sum_eq_zero (fun j _ => show bil (F (some j)) _ _ = 0 by
      rw [←eval_pull,ht]
      rfl),add_zero] at hs
    change bil (pull _ _ _) x y = 0
    rw [eval_pull]
    exact hs

lemma tops_zero (h : F ∈ D.rel) (hf : D.tops F = 0) (i : Option ι)
    {v w : V} (hv : v ∈ D.P i) (hw : w ∈ D.P i) : bil (F i) v w = 0 := by
  rw [replace_both h i hv hw,full_top h hf]
  rfl

lemma only_zero (h : F ∈ D.rel) (hf : D.tops F = 0) (i : Option ι)
    {v w : V} (hv : ∀ j, j ≠ i → v ∈ D.P j)
    (hw : ∀ j, j ≠ i → w ∈ D.P j) : bil (F i) v w = 0 := by
  have he := h.1 v w
  rw [sum_eq_single i (fun j _ hj => tops_zero h hf j (hv j hj) (hw j hj))
    (fun hh => False.elim (hh (mem_univ i)))] at he
  exact he

lemma side_zero (h : F ∈ D.rel) (hf : D.tops F = 0) (i : Option ι)
    {v : V} (hv : ∀ j, j ≠ i → v ∈ D.P j) (w : V) : bil (F i) v w = 0 := by
  obtain ⟨y,hy,hz⟩ := D.privatePart i w
  have h₀ := only_zero h hf i hv hz
  have h₁ : bil (F i) v (w-y) = 0 := by
    rw [replace_right h i v hy]
    exact only_zero h hf i hv (fun j _ => D.common j _)
  rwa [map_sub,h₀,sub_zero] at h₁

lemma vanish (h : F ∈ D.rel) (hf : D.tops F = 0) : F = 0 := by
  funext i
  apply ext2
  intro v w
  obtain ⟨x,hx,hx'⟩ := D.privatePart i v
  obtain ⟨y,hy,hy'⟩ := D.privatePart i w
  have h₀ := tops_zero h hf i hx hy
  rw [map_sub (bil (F i)),LinearMap.sub_apply,side_zero h hf i hx',sub_zero,
    map_sub,reflect _ v y,side_zero h hf i hy',neg_zero,sub_zero] at h₀
  exact h₀

lemma trace_rank (D : Chart K V X ι) : finrank K (D.rel.map D.tops) = finrank K D.rel := by
  rw [←LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro u v e
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply vanish (D.rel.sub_mem u.property v.property)
  rw [map_sub]
  exact sub_eq_zero.mpr e

end Chart

end BilinearMoments
end
