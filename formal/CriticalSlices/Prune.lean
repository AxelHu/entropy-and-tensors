import CriticalSlices.Growth

/-! Prune at most one thin zone in each new direction. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {B : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {R C M m r : ℝ} {S : Submodule ℝ E} {f : B → E}
    {ι : Type*} {L : ι → Submodule ℝ E}

lemma Frames.prune (hg : Frames S L r R) (h : Crowd.{v,u} E R C) (hC : 0 < C)
    (hs : ∀ x y, x ≠ y → 1 < ‖f x - f y‖)
    (hM : 0 < M) (b : Finset B) (hb : b.Nonempty)
    (hB : ∀ x ∈ b, ((tube f S (finrank ℝ S*r) b x).card:ℝ) < (M/C)^(finrank ℝ S)) :
    ∃ i, ∃ a ⊆ b, (b.card:ℝ)/((finrank ℝ S:ℝ)+1) ≤ a.card ∧ Narrow f (L i) r M a := by
  let N := (b.card:ℝ)/((finrank ℝ S:ℝ)+1)
  have he : N*((finrank ℝ S:ℝ)+1) = b.card := div_mul_cancel₀ _ (by positivity)
  have hn : 0 < N := div_pos (Nat.cast_pos.mpr (card_pos.mpr hb)) (by positivity)
  by_contra hno
  have aux (k : ℕ) (hk : k ≤ finrank ℝ S) :
      ∃ T : Submodule ℝ E, T ≤ S ∧ finrank ℝ T = k ∧ ∃ a ⊆ b,
        (b.card:ℝ) ≤ a.card+k*N ∧
        ∀ x ∈ a, (M/C)^k ≤ ((tube f T (k*r) b x).card:ℝ) := by
    induction k with
    | zero =>
      refine ⟨⊥,bot_le,finrank_bot _ _,b,Subset.rfl,by simp,fun x hx => ?_⟩
      rw [pow_zero]
      have hh := card_pos.mpr (show (tube f ⊥ ((0:ℕ)*r) b x).Nonempty from
        ⟨x,mem_filter.mpr ⟨hx,by simp⟩⟩)
      exact_mod_cast hh
    | succ k ih =>
      obtain ⟨T,ht,ha,a,hab,hsize,hl⟩ := ih (by omega)
      obtain ⟨i,hi,hd,hr⟩ := hg T (lt_of_le_of_ne ht (fun e => by rw [e] at ha;omega))
      rw [ha] at hd hr
      let u := a.filter fun x => ((tube f (L i) r a x).card:ℝ) ≤ M
      have hu : (u.card:ℝ) < N := by
        by_contra! hh
        exact hno ⟨i,u,(filter_subset _ _).trans hab,hh,thin_zone _ _ _ _ hM.le _⟩
      refine ⟨T ⊔ L i,sup_le ht hi,hd,a \ u,sdiff_subset.trans hab,?_,?_⟩
      · have hj : ((a \ u).card:ℝ) + (u.card:ℝ) = a.card := by
          exact_mod_cast card_sdiff_add_card_eq_card (show u ⊆ a from filter_subset _ _)
        rw [Nat.cast_succ]
        linarith only [hsize,hu,hj]
      · intro x hx
        obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
        have hh : M ≤ ((tube f (L i) r a x).card:ℝ) :=
          le_of_not_gt fun e => hm (mem_filter.mpr ⟨hx,e.le⟩)
        rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
        exact grow_tube h hC hs hr (by positivity) hh hl
  obtain ⟨T,ht,ha,a,hab,hsize,hl⟩ := aux _ le_rfl
  have ht' := Submodule.eq_of_le_of_finrank_le ht ha.ge
  subst T
  have hpos : 0 < (a.card:ℝ) := by linarith only [he,hsize,hn]
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  exact (hB x (hab hx)).not_ge (hl x hx)

end FixedSlices
