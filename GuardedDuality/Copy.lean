import GuardedDuality.Glue

/-! # Gluing two overlapping marginal laws -/
namespace GuardedDuality.Law
open scoped Classical
noncomputable section

variable {Ω α B : Type*} [Fintype Ω] (u : Law Ω) (f : α → Ω → B) (L R : Set α)

abbrev pullback := u.glued f (L ∩ R)

def sample (i : α) (x : Pair f (L ∩ R)) := if i ∈ L then f i x.val.1 else f i x.val.2

variable {S : Set α}

omit [Fintype Ω] in
lemma onL (h : S ⊆ L) (z w : Pair f (L ∩ R)) :
    matchOn (sample f L R) S z w ↔ matchOn f S z.val.1 w.val.1 := by
  unfold matchOn
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp [sample,h hi]

omit [Fintype Ω] in
lemma onR (h : S ⊆ R) (z w : Pair f (L ∩ R)) :
    matchOn (sample f L R) S z w ↔ matchOn f S z.val.2 w.val.2 := by
  unfold matchOn
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  by_cases t : i ∈ L
  · simp [sample,t,z.property i ⟨t,h hi⟩,w.property i ⟨t,h hi⟩]
  · simp [sample,t]

lemma left_mass (h : S ⊆ L) (z : Pair f (L ∩ R)) :
    (u.pullback f L R).mass (sample f L R) S z = u.mass f S z.val.1 := by
  have t := u.fst f (L ∩ R) (fun x => if matchOn f S z.val.1 x then 1 else 0)
  simpa [mass,pullback,glued,mul_ite,onL f L R h] using t

lemma right_mass (h : S ⊆ R) (z : Pair f (L ∩ R)) :
    (u.pullback f L R).mass (sample f L R) S z = u.mass f S z.val.2 := by
  have t := u.snd f (L ∩ R) (fun x => if matchOn f S z.val.2 x then 1 else 0)
  simpa [mass,pullback,glued,mul_ite,onR f L R h] using t

lemma left (h : S ⊆ L) :
    (u.pullback f L R).H (sample f L R) S = u.H f S := by
  unfold H
  simp_rw [u.left_mass f L R h]
  exact u.fst f (L ∩ R) (fun x => -Real.log (u.mass f S x))

lemma right (h : S ⊆ R) :
    (u.pullback f L R).H (sample f L R) S = u.H f S := by
  unfold H
  simp_rw [u.right_mass f L R h]
  exact u.snd f (L ∩ R) (fun x => -Real.log (u.mass f S x))

lemma joined (z : Pair f (L ∩ R)) :
    (u.pullback f L R).mass (sample f L R) (L ∪ R) z =
    u.mass f L z.val.1 * u.mass f R z.val.2 / u.mass f (L ∩ R) z.val.1 := by
  rw [← u.rectangle f (L ∩ R) Set.inter_subset_left Set.inter_subset_right]
  apply Finset.sum_congr rfl
  intro t _
  have e : matchOn (sample f L R) (L ∪ R) z t ↔ matchOn (sample f L R) L z t ∧
        matchOn (sample f L R) R z t :=
    ⟨fun g => ⟨g.mono Set.subset_union_left,g.mono Set.subset_union_right⟩,
      fun g => g.1.union g.2⟩
  rw [e,onL f L R (Set.Subset.refl _),onR f L R (Set.Subset.refl _)]
  by_cases h : matchOn f L z.val.1 t.val.1 ∧ matchOn f R z.val.2 t.val.2
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem independent :
    (u.pullback f L R).H (sample f L R) L + (u.pullback f L R).H (sample f L R) R =
    (u.pullback f L R).H (sample f L R) (L ∩ R) +
      (u.pullback f L R).H (sample f L R) (L ∪ R) := by
  unfold H
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [u.left_mass f L R (Set.Subset.refl _),u.right_mass f L R (Set.Subset.refl _),
    u.left_mass f L R Set.inter_subset_left,u.joined f L R,
    Real.log_div (mul_pos (u.live _ _ _) (u.live _ _ _)).ne' (u.live _ _ _).ne',
    Real.log_mul (u.live _ _ _).ne' (u.live _ _ _).ne']
  ring

end
end GuardedDuality.Law
