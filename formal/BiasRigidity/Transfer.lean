import BiasSpectrum.Replacement

/-! An equality of endpoint biases preserves every vanishing fiber
at each intermediate replacement. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

private lemma reverse_fiber {U : Type} [AddCommGroup U] [Fintype U]
    {m : U → U → U} {f g : U → A} (hm : Switch m)
    (hf : LinearAt m f) (hg : LinearAt m g) (χ : AddChar A ℂ)
    (he : bias χ f ≤ bias χ g)
    (h : ∀ x, fiber hg χ x = 0 → fiber hf χ x = 0) :
    ∀ x, fiber hf χ x = 0 → fiber hg χ x = 0 := by
  rw [bias,bias,mean_fiber hm hf,mean_fiber hm hg,
    Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card] at he
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,
    Complex.norm_natCast] at he
  have hn := Nat.cast_le.mp ((div_le_div_iff_of_pos_right
    (Nat.cast_pos.mpr Fintype.card_pos)).mp he)
  have heq := Finset.eq_of_subset_of_card_le
    (show Finset.univ.filter (fun x => fiber hg χ x = 0) ⊆
      Finset.univ.filter (fun x => fiber hf χ x = 0) from
      fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h x (Finset.mem_filter.mp hx).2⟩) hn
  intro x hx
  exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩ :
    x ∈ Finset.univ.filter (fun t => fiber hg χ t = 0))).2

variable [Fintype κ] [∀ i, Fintype (X i)] [∀ s, Fintype (H s)]

lemma center_le (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ)
    (D : Finset (Slot κ)) : bias χ P ≤ bias χ (fun x => P (assign F D x)) := by
  have hh : ∀ E : Finset (Slot κ), bias χ (fun x => P (assign F (D ∪ E) x)) ≤
      bias χ (fun x => P (assign F D x)) := by
    intro E
    induction E using Finset.induction_on with
    | empty => simp only [Finset.union_empty,le_refl]
    | @insert s E _ ih =>
      rw [Finset.union_insert]
      by_cases h : s ∈ D ∪ E
      · rwa [Finset.insert_eq_of_mem h]
      exact (replace_one hp hf χ h).trans ih
  have he : mean χ (fun x => P (assign F Finset.univ x)) = mean χ P := by
    rw [mean,prod_mean]
    have a : ∀ x y, assign F Finset.univ (x,y) = y := by
      intro x y;funext s;simp [assign]
    simp only [a,Fintype.expect_const,mean]
  have hu : D ∪ Finset.univ = Finset.univ := by ext;simp
  simpa only [hu,bias,he] using hh Finset.univ

theorem transfer (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ)
    (he : bias χ (fun x => P (assemble F x)) = bias χ P)
    {D : Finset (Slot κ)} {s : Slot κ} (hs : s ∉ D)
    {i : κ} (hi : i ∈ s.val)
    (x : (∀ i, X i) × (∀ t, H t))
    (hx : ∀ y, χ (P (assign F D (sweep i x y))) = 1) :
    ∀ y, χ (P (assign F (insert s D) (sweep i x y))) = 1 := by
  have hb := (replace_many hp hf χ D).trans (he.le.trans (center_le hp hf χ (insert s D)))
  have hm : ∀ a, fiber (hp.assign hf (insert s D) i) χ a = 0 →
      fiber (hp.assign hf D i) χ a = 0 := by
    intro a h
    ext y
    let z := (y.1,Function.update y.2 s (F s (input i a.1 y.1)))
    have hz : assign F (insert s D) (sweep i a z) = assign F D (sweep i a y) := by
      funext t
      by_cases ht : t = s
      · subst t;simp [assign,sweep,incident,z,hs,hi]
      simp [assign,sweep,incident,z,ht]
    have h₀ := DFunLike.congr_fun h z
    simp only [fiber_apply,AddChar.zero_apply,hz] at h₀ ⊢
    exact h₀
  have h := reverse_fiber (sweep_switch i) (hp.assign hf D i) (hp.assign hf _ i) χ hb hm x
    (by ext y;exact hx y)
  exact fun y => DFunLike.congr_fun h y

end
end BiasRigidity
