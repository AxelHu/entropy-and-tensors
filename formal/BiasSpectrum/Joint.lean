import BiasSpectrum.Slots

/-! Maximal-support Fourier cancellation without a box-norm loss. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical

variable {κ : Type*} [DecidableEq κ] {A : Type*} [AddCommGroup A]
  {X : κ → Type*} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type*} [∀ s, AddCommGroup (H s)]

variable {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}


def blockChar (χ : AddChar (∀ s, H s) ℂ) (s : Slot κ) : AddChar (H s) ℂ :=
  χ.compAddMonoidHom (packHom (Pi.single s) (fun _ _ => Pi.single_add _ _ _))

def trim (J : Finset κ) (x : ∀ s, H s) : ∀ s, H s :=
  fun s => if J ⊆ s.val then x s else 0

lemma trim_add (J : Finset κ) (x y : ∀ s, H s) :
    trim J (x+y) = trim J x + trim J y := by
  funext s
  by_cases h : J ⊆ s.val <;> simp [trim,h]

variable [Fintype κ] {χ : AddChar (∀ s, H s) ℂ}

lemma active_block (hχ : χ ≠ 0) : ∃ s, blockChar χ s ≠ 0 := by
  by_contra! he
  apply hχ
  ext x
  rw [AddChar.zero_apply]
  refine Pi.single_induction (fun y => χ y = 1) x (χ.map_zero_eq_one) ?_ ?_
  · intro a b ha hb;rw [χ.map_add_eq_mul,ha,hb,one_mul]
  · intro s v
    exact DFunLike.congr_fun (he s) v

lemma maximal_block (hχ : χ ≠ 0) : ∃ s, blockChar χ s ≠ 0 ∧
    ∀ x, χ (trim s.val x) = blockChar χ s (x s) := by
  let D := Finset.univ.filter (fun s => blockChar χ s ≠ 0)
  obtain ⟨s,hs,hm⟩ := D.exists_max_image (fun s => s.val.card) (by
    obtain ⟨s,hs⟩ := active_block hχ
    exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩)
  refine ⟨s,(Finset.mem_filter.mp hs).2,?_⟩
  intro x
  refine Pi.single_induction (fun y => χ (trim s.val y) = blockChar χ s (y s)) x ?_ ?_ ?_
  · have h₀ : trim s.val (0 : ∀ s, H s) = 0 := by funext;simp [trim]
    simp [h₀]
  · intro a b ha hb
    rw [trim_add,χ.map_add_eq_mul,Pi.add_apply,AddChar.map_add_eq_mul,ha,hb]
  intro t v
  have h₁ : trim s.val (Pi.single t v : ∀ s, H s) =
      if s.val ⊆ t.val then Pi.single t v else 0 := by
    funext i
    by_cases hi : i = t
    · subst i;by_cases hl : s.val ⊆ t.val <;> simp [trim,hl]
    · by_cases hl : s.val ⊆ t.val <;> simp [trim,hl,hi]
  rw [h₁]
  by_cases h : s = t
  · subst t;rw [if_pos (show s.val ⊆ s.val from Finset.Subset.refl _),Pi.single_eq_same];rfl
  rw [Pi.single_eq_of_ne h,AddChar.map_zero_eq_one]
  split_ifs with h'
  · have hh : blockChar χ t = 0 := by
      by_contra hh
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le h'
        (hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))))
    exact DFunLike.congr_fun hh v
  · exact χ.map_zero_eq_one

variable [∀ i, Fintype (X i)]

omit [Fintype κ] [∀ i, Fintype (X i)] in
private lemma keep_linear (hf : Realizes F) (J : Finset κ) (i : κ) :
    LinearAt (input i) (fun x => trim (insert i J) (assemble F x)) := by
  intro x y z
  funext s
  by_cases h : insert i J ⊆ s.val
  · have hi : i ∈ s.val := h (Finset.mem_insert_self _ _)
    simpa only [trim,assemble,Pi.add_apply,if_pos h] using (hf s).1 _ hi x y z
  · simp only [trim,if_neg h,Pi.add_apply,add_zero]

omit [Fintype κ] [∀ i, Fintype (X i)] in
private lemma difference_fixed (hf : Realizes F) (J : Finset κ) (i : κ)
    (x y : ∀ i, X i) :
    trim J (assemble F (input i x y)) - trim (insert i J) (assemble F (input i x y)) =
      trim J (assemble F x) - trim (insert i J) (assemble F x) := by
  funext s
  by_cases hi : i ∈ s.val
  · simp [trim,Finset.insert_subset_iff,hi]
  · simp [trim,Finset.insert_subset_iff,hi,assemble,(hf s).2 i hi]

variable [∀ s, Fintype (H s)]

lemma retain (hf : Realizes F) (χ : AddChar (∀ s, H s) ℂ) (J : Finset κ) :
    bias χ (assemble F) ≤ bias χ (fun x => trim J (assemble F x)) := by
  induction J using Finset.induction_on with
  | empty =>
    have e : (fun x => trim ∅ (assemble F x)) = assemble F := by
      funext x s; simp [trim]
    rw [e]
  | @insert i J _ ih =>
    let g := fun x => χ (trim J (assemble F x) - trim (insert i J) (assemble F x))
    have hg : ∀ x y, g (input i x y) = g x :=
      fun _ _ => congrArg χ (difference_fixed hf J i _ _)
    have e := bias_drop (input_switch i) (keep_linear hf J i) χ g hg (fun _ => χ.norm_apply _)
    apply ih.trans
    simpa only [bias,mean,g,←AddChar.map_add_eq_mul,add_sub_cancel] using e

theorem joint (hf : Realizes F) (hχ : χ ≠ 0) :
    ∃ s, ∃ ψ : AddChar (H s) ℂ, ψ ≠ 0 ∧ bias χ (assemble F) ≤ bias ψ (F s) := by
  obtain ⟨s,hs,he⟩ := maximal_block hχ
  refine ⟨s,blockChar χ s,hs,?_⟩
  have h := retain hf χ s.val
  simpa only [bias,mean,he,assemble] using h

#print axioms joint

end
end BiasSpectrum
