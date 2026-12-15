import ExactTuza.Rows

/-! Counting early choices layer by layer proves the conditional weight identity using finite sums only. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

variable {V : Type} [DecidableEq V] {B Q X R : Finset V} {j : ℕ}

lemma small_choices (B Q : Finset V) (j : ℕ) :
    ((B ∪ Q).powersetCard j).filter (· ⊆ Q) = Q.powersetCard j := by
  ext R
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans subset_union_right,h.2⟩,h.1⟩⟩

lemma large_count (hd : Disjoint B Q) (hj : #Q ≤ j) :
    #(((B ∪ Q).powersetCard j).filter (Q ⊆ ·)) = (#B).choose (j - #Q) := by
  rw [← card_powersetCard]
  refine card_bij' (fun R _ => R \ Q) (fun T _ => T ∪ Q) ?_ ?_ ?_ ?_
  · intro R hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    obtain ⟨hs,hl⟩ := mem_powersetCard.mp hr
    exact mem_powersetCard.mpr ⟨fun _ hx =>
      (mem_union.mp (hs (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2,
      by rw [card_sdiff_of_subset he,hl]⟩
  · intro T ht
    obtain ⟨hs,hl⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union hs Subset.rfl,
      by rw [card_union_of_disjoint (hd.mono_left hs),hl,Nat.sub_add_cancel hj]⟩,
      subset_union_right⟩
  · exact fun R hr => sdiff_union_of_subset (mem_filter.mp hr).2
  · exact fun T ht => union_sdiff_cancel_right (hd.mono_left (mem_powersetCard.mp ht).1)

lemma layer (hd : Disjoint B Q) (j : ℕ) :
    ∑ R ∈ (B ∪ Q).powersetCard j, value B Q R =
      (↑((#B + #Q).choose j):ℝ) * mass #B #Q := by
  rcases lt_or_ge j #Q with hj|hj
  · rw [← early_mass hj.le,← nsmul_eq_mul,← card_powersetCard j Q,← sum_const,
      ← small_choices B Q,sum_filter]
    exact sum_congr rfl (fun R hR => value_small hR hj hd)
  rw [← late_mass hj,← nsmul_eq_mul,← large_count hd hj,← sum_const,sum_filter]
  exact sum_congr rfl (fun R hR => value_large hR hj hd)

lemma value_local {R' : Finset V} (h : R ∩ (B ∪ Q) = R' ∩ (B ∪ Q)) :
    value B Q R = value B Q R' := by
  have hb (x) (hx : x ∈ B ∪ Q) : x ∈ R ↔ x ∈ R' := by
    simpa [hx] using (show x ∈ R ∩ (B ∪ Q) ↔ x ∈ R' ∩ (B ∪ Q) by rw [h])
  have e : Q ⊆ R ↔ Q ⊆ R' := ⟨fun ht _ hx =>
    (hb _ (mem_union_right _ hx)).mp (ht hx),fun ht _ hx =>
    (hb _ (mem_union_right _ hx)).mpr (ht hx)⟩
  have u : B ∩ R = B ∩ R' := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx,hb x (mem_union_left _ hx)]
    simp [hx]
  have v : Q \ R = Q \ R' := by
    ext x
    by_cases hx : x ∈ Q
    · simp [hx,hb x (mem_union_right _ hx)]
    simp [hx]
  simp only [value,e,u,v,disjoint_iff_inter_eq_empty]

lemma avg_value (p : ℝ) (hd : Disjoint B Q) (hs : B ∪ Q ⊆ X) :
    avg p X (value B Q) = mass #B #Q := by
  rw [avg_restrict hs (fun _ _ he => value_local he)]
  conv_rhs => rw [← avg_const p (B ∪ Q) (mass #B #Q)]
  rw [avg,avg,sum_powerset,sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  have e (f : Finset V → ℝ) :
      ∑ R ∈ (B ∪ Q).powersetCard j, wt p #(B ∪ Q) #R * f R =
      wt p #(B ∪ Q) j * ∑ R ∈ (B ∪ Q).powersetCard j, f R := by
    rw [mul_sum]
    exact sum_congr rfl fun R hR => by rw [(mem_powersetCard.mp hR).2]
  rw [e,e (fun _ => mass #B #Q),layer hd,sum_const,card_powersetCard,nsmul_eq_mul,
    card_union_of_disjoint hd]

end ExactTuza
