import CommutingGraph.Edge

/-! Bounding the cost of relaxing a single edge. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

lemma size_one (N : Subgroup H) : 1 ≤ size N := by
  rw [size,cells_card,Nat.one_le_cast]
  exact Nat.card_pos

lemma size_mono {J G : Subgroup H} (h : J ≤ G) : size J ≤ size G :=
  Nat.cast_le.mpr (Finset.card_le_card (cells_mono h))

lemma normed_nonneg (N A B : Subgroup H) : 0 ≤ normed N A B :=
  div_nonneg (div_nonneg (raw_nonneg _ _ _) (size_pos _).le) (size_pos _).le

variable {N J : Subgroup H} {E F : Finset (V × V)} {i j : V}

lemma fee_bounds (h : stable J N) (hij : i ≠ j) (he : ¬adj E i j) (hf : ¬adj F i j)
    (f : V → H) : 0 ≤ fee J N E F i j f ∧ fee J N E F i j f ≤ normed N J J := by
  rw [fee_formula h hij he hf]
  split
  · have hm := mul_nonneg (pow_nonneg (inv_nonneg.mpr (size_pos N).le) F.card)
      (raw_nonneg N (choices h E F f i) (choices h E F f j))
    have ht : size J ≤ size (⊤ : Subgroup H) := size_mono le_top
    refine ⟨div_nonneg (div_nonneg hm (size_pos _).le) (size_pos _).le,?_⟩
    refine div_le_div₀ (div_nonneg (raw_nonneg _ _ _) (size_pos _).le) ?_ (size_pos J) ht
    refine div_le_div₀ (raw_nonneg _ _ _) ?_ (size_pos J) ht
    refine (mul_le_of_le_one_left (raw_nonneg _ _ _) ?_).trans
      (raw_mono N (choices_le h E F f i) (choices_le h E F f j))
    exact pow_le_one₀ (inv_nonneg.mpr (size_pos N).le) (inv_le_one_of_one_le₀ (size_one N))
  exact ⟨le_rfl,normed_nonneg _ _ _⟩

omit [Fintype H] [DecidableEq V] in
lemma valid_one (J N : Subgroup H) (E F : Finset (V × V)) :
    valid J N E F 1 := by
  simp [valid,inside,holds]

lemma fee_strict (h : stable J N) (hij : i ≠ j) (he : ¬adj E i j) (hf : ¬adj F i j)
    (hn : N ≠ ⊥) : 0 < fee J N E F i j 1 := by
  have hs : sweep (1 : V → H) i j 1 1 = 1 := by ext;simp [sweep,put]
  rw [fee_formula h hij he hf,hs,if_pos (valid_one _ _ _ _)]
  exact div_pos (div_pos (mul_pos (pow_pos (inv_pos.mpr (size_pos N)) _)
    (raw_pos _ _ _ hn)) (size_pos _)) (size_pos _)

variable [Fintype V]

def mass (J N : Subgroup H) (E F : Finset (V × V)) : ℝ := 𝔼 f, weight J N E F f

lemma fee_mean (J N : Subgroup H) (E F : Finset (V × V)) (i j : V) :
    (𝔼 f, fee J N E F i j f) =
      mass J N (insert (i,j) E) F - mass J N E (insert (i,j) F) := by
  simp only [fee,Finset.expect_sub_distrib,sweep_mean,mass]

lemma expect_strict {I : Type*} [Fintype I] {f : I → ℝ}
    (h : ∀ i, 0 ≤ f i) {i : I} (hi : 0 < f i) : 0 < 𝔼 k, f k := by
  haveI : Nonempty I := ⟨i⟩
  rw [Fintype.expect_eq_sum_div_card]
  exact div_pos (Finset.sum_pos' (fun j _ => h j) ⟨i,Finset.mem_univ _,hi⟩)
    (Nat.cast_pos.mpr Fintype.card_pos)

end CommutingGraph
