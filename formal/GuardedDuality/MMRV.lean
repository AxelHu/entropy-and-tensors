import GuardedDuality.Copy

/-! # MMRV for every conditioned finite entropy vector -/
namespace GuardedDuality
open Point SecretForcing
open scoped Classical

variable {α Ω B : Type*} [Fintype Ω] (u : Law Ω) (ξ : α → Ω → B)
    (F : Set α) {f : Point → α}

theorem Law.conditioned (inj : Function.Injective f) :
    Glued (profile ((u.rank ξ).contract F) f) := by
  let L := slots f {a,b,c} ∪ F
  let R := slots f {b,c,d,e} ∪ F
  let v := (u.pullback ξ L R).rank (Law.sample ξ L R)
  have l (T : Set α) (h : T ⊆ L) : v.h T = u.H ξ T := u.left ξ L R h
  have r (T : Set α) (h : T ⊆ R) : v.h T = u.H ξ T := u.right ξ L R h
  have abc : L ∩ R = slots f {b,c} ∪ F := by
    unfold L R
    rw [← Set.inter_union_distrib_right]
    simp only [slots,← Set.image_inter inj,← Finset.coe_inter]
    rw [show ({a,b,c} ∩ {b,c,d,e} : Finset Point) = {b,c} by decide]
  have full : L ∪ R = slots f {a,b,c,d,e} ∪ F := by
    have h : slots f {a,b,c} ∪ slots f {b,c,d,e} = slots f {a,b,c,d,e} := by
      simp only [slots,← Set.image_union,← Finset.coe_union]
      rw [show ({a,b,c} ∪ {b,c,d,e} : Finset Point) = {a,b,c,d,e} by decide]
    unfold L R
    rw [← h]
    tauto_set
  refine ⟨profile (v.contract F) f,submod_profile _ _,?_,?_⟩
  · intro S hs
    change u.H ξ (slots f S ∪ F) - u.H ξ F = v.h (slots f S ∪ F) - v.h F
    rw [l F Set.subset_union_right]
    rcases hs with hs|hs
    · rw [l (slots f S ∪ F) (Set.union_subset_union_left F (Set.image_mono (Finset.coe_subset.mpr hs)))]
    · rw [r (slots f S ∪ F) (Set.union_subset_union_left F (Set.image_mono (Finset.coe_subset.mpr hs)))]
  · have fact : v.h L + v.h R = v.h (L ∩ R) + v.h (L ∪ R) := u.independent ξ L R
    rw [abc,full] at fact
    change v.h L - v.h F + (v.h R - v.h F) =
      v.h (slots f {b,c} ∪ F) - v.h F + (v.h (slots f {a,b,c,d,e} ∪ F) - v.h F)
    linarith only [fact]

theorem Law.mmrv_nonnegative (inj : Function.Injective f) :
    0 ≤ mmrv (profile ((u.rank ξ).contract F) f) :=
  (u.conditioned ξ F inj).nonnegative

theorem Law.normalized {r : Rank α} {k : ℝ} (positive : 0 ≤ k)
    (scale : ∀ S, r.h S = k * u.H ξ S) (inj : Function.Injective f) :
    0 ≤ mmrv (profile (r.contract F) f) := by
  have same (S) : profile (r.contract F) f S = k * profile ((u.rank ξ).contract F) f S := by
    change r.h (slots f S ∪ F) - r.h F = k * (u.H ξ (slots f S ∪ F) - u.H ξ F)
    rw [scale,scale,mul_sub]
  have a := mul_nonneg positive (u.mmrv_nonnegative ξ F inj)
  unfold mmrv at a ⊢
  simp only [same]
  linarith only [a]

end GuardedDuality
