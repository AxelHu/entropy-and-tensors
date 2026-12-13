import ClassThree.Loss

/-! # Each nontrivial kernel loses strictly less than its full order over a rigid quotient -/
namespace ClassThree
open Subgroup
variable {G : Type*} [Group G] {A B C D N : Subgroup G}
variable [Finite G] [N.Normal]

theorem MaxLoss.forbidden (h : MaxLoss A B C D N) (n : N ≠ ⊥)
    (z : Fill (A ⊔ N) (B ⊔ N) (C ⊔ N) D) : False := by
  have a : N ≤ A ⊔ N := le_sup_right
  have b : N ≤ B ⊔ N := le_sup_right
  have sub : (C ⊔ N) ⊓ D ≤ C ⊓ D := by
    intro t ht
    refine ⟨?_,ht.2⟩
    obtain ⟨⟨y,hy,z,hz,ey⟩,⟨p,hp,q,hq,ep⟩⟩ := z t ht
    rw [h.right.one.2.2] at hp
    rw [h.left.right.one.2.2] at hq
    obtain ⟨u,hu,r,hr,v⟩ := mem_sup_of_normal_right.mp hy.2
    have ha : u ∈ (A ⊔ N) ⊓ C :=
      ⟨by simpa [←v] using (A ⊔ N : Subgroup G).div_mem hy.1 (a hr),hu⟩
    rw [h.one.2.2] at ha
    have k : u⁻¹*t ∈ B ⊔ N := by
      rw [←ey,←v,mul_assoc,inv_mul_cancel_left]
      exact (B ⊔ N : Subgroup G).mul_mem (b hr) hz.1
    have l : u⁻¹*p ∈ B := by
      apply reflectMeet h.one.2.1 h.one.1
      refine ⟨?_,A.mul_mem (A.inv_mem ha.1) hp.1⟩
      have q' := (le_sup_left : B ≤ B ⊔ N) hq.1
      simpa [←ep,←mul_assoc] using (B ⊔ N : Subgroup G).div_mem k q'
    have u' : u⁻¹*t ∈ B := by
      rw [←ep,←mul_assoc]; exact B.mul_mem l hq.1
    have tc : u⁻¹*t ∈ C := by
      apply reflectMeet h.left.one.2.2 h.left.one.1
      exact ⟨(C ⊔ N : Subgroup G).mul_mem
        ((C ⊔ N : Subgroup G).inv_mem ((le_sup_left : C ≤ C ⊔ N) hu)) ht.1,u'⟩
    simpa using C.mul_mem hu tc
  apply n
  exact (wt_eq bot_le (by linarith only [h.last,wt_le sub,wt_zero (⊥ : Subgroup G)])).symm

theorem strictLossOfRigid (A B C D : Subgroup G) (n : N ≠ ⊥) (good : Holds (G ⧸ N))
    (rigid : Rigid (G ⧸ N)) : score A B C D < wt N := by
  have a : N ≤ A ⊔ N := le_sup_right
  have b : N ≤ B ⊔ N := le_sup_right
  have c : N ≤ C ⊔ N := le_sup_right
  have d : N ≤ D ⊔ N := le_sup_right
  by_contra! bad
  have h : MaxLoss A B C D N := by
    unfold MaxLoss
    rw [← qscore a b c d]
    exact ((ing_iff _ _ _ _).mp (good _ _ _ _)).trans (sub_nonneg.mpr bad)
  apply h.forbidden n
  suffices z : Fill (A ⊔ N) (B ⊔ N) (C ⊔ N) (D ⊔ N) from (z.right.backC a b).right
  apply Fill.lift b c d
  apply rigid
  rw [qscore a b c d]
  exact (sub_nonneg.mpr bad).trans ((firstLoss A B C D N).trans
    ((growB B C D a).trans ((growC C D a b).trans (growD _ _ a b))))

theorem strictLoss (A B C D : Subgroup G) (n : N ≠ ⊥)
    (h : upperCentralSeries (G ⧸ N) 3 = ⊤) : score A B C D < wt N := by
  haveI := low_iff.mpr h
  exact strictLossOfRigid _ _ _ _ n (by_order _ _ rfl) (rigid_by_order _ _ rfl)

end ClassThree
