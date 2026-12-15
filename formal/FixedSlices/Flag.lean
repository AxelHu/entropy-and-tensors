import FixedSlices.Buckets

/-! A single flag charges either missing total entropy or missing fiber entropy. -/
noncomputable section
namespace FixedSlices.Buckets
open Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
variable {Ω I J Q : Type*} [Fintype Ω]
  (k : Ω → I) (g : Ω → J) (q : Ω → Q) (T : Ω → ℝ)


variable (μ : Law Ω)

lemma by_card (a : Ω → ℝ) (h : ∀ x (s : Finset Ω), (∀ y ∈ s, k y = k x) →
    Set.InjOn q (↑s : Set Ω) → ((s : Finset Ω).card:ℝ) ≤ Real.exp (a x)) :
    CE μ k q ≤ mean μ a := by
  have hb := CE_support μ q k (A:=fun x => Real.exp (a x))
    (fun _ _ => Real.exp_pos _) (by
      intro x _
      obtain ⟨s,hs,hi,hh⟩ := transversal q (univ.filter fun y => k y = k x)
      refine ⟨s.image q,?_,fun y _ hy => ?_⟩
      · rw [card_image_of_injOn hi]
        exact h _ _ (fun z hz => (mem_filter.mp (hs hz)).2) hi
      · exact mem_image.mpr (hh y (mem_filter.mpr ⟨mem_univ _,hy⟩)))
  simpa only [Real.log_exp] using hb

lemma charge {a b t : ℝ} (L : Ω → ℝ) (l : Ω → ℝ)
    (ht : ∀ x y, k x = k y → L x = L y)
    (h₁ : ∀ x (s : Finset Ω), (∀ y ∈ s, k y = k x) → Set.InjOn q (↑s : Set Ω) →
        (s.card:ℝ) ≤ Real.exp (a*L x))
    (h₂ : ∀ x (s : Finset Ω), (∀ y ∈ s, k y = k x ∧ g y = g x) →
        Set.InjOn q (↑s : Set Ω) → (s.card:ℝ) ≤ Real.exp (b*L x))
    (none : ∀ x s, Valid k g q (fun x => Real.exp ((b-t)*L x)) x s →
        (s.card:ℝ) ≤ Real.exp ((a-t)*L x)) :
    2 * CE μ l q ≤ (a+b-t)*mean μ L + 2*(μ.H k + Real.log 2) + μ.H g := by
  let r x := Real.exp ((b-t)*L x)
  let f := used k g q r
  let j := finer k f
  let c := finer j g
  let u x := (if f x then a-t else a)*L x
  let v x := (if f x then b else b-t)*L x
  have left : CE μ j q ≤ mean μ u := by
    apply by_card
    intro x s hs hi
    have hh (y) (hy : y ∈ s) : k y = k x ∧ f y = f x := Prod.mk.inj (hs _ hy)
    unfold u
    split
    next he =>
      have le : s.image q ⊆ (best k g q r x).image q := by
        intro i hi'
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hi'
        have h' : used k g q r y = true := (hh _ hy).2.trans he
        rw [used,best_eq k g q r (hh _ hy).1] at h'
        exact of_decide_eq_true h'
      have hs' := (card_le_card le).trans card_image_le
      rw [card_image_of_injOn hi] at hs'
      exact (Nat.cast_le.mpr hs').trans (none x _ (best_spec k g q r x).1)
    next => exact h₁ x s (fun y hy => (hh y hy).1) hi
  have right : CE μ c q ≤ mean μ v := by
    apply by_card
    intro x s hs hi
    have hh (y) (hy : y ∈ s) : (k y = k x ∧ f y = f x) ∧ g y = g x := by
      obtain ⟨u',v'⟩ := Prod.mk.inj (hs y hy)
      exact ⟨Prod.mk.inj u',v'⟩
    unfold v
    split
    next => exact h₂ x s (fun y hy => ⟨(hh y hy).1.1,(hh y hy).2⟩) hi
    next he =>
      apply (residual k g q r (fun x y e => by simp only [r,ht x y e])
        (fun _ => Real.exp_pos _) x s _ hi).le
      intro y hy
      exact ⟨(hh y hy).1.1,(hh y hy).2,(hh y hy).1.2.trans (Bool.not_eq_true _ |>.mp he)⟩
  have hsum : mean μ u + mean μ v = (a+b-t)*mean μ L := by
    rw [←mean_add]
    have he : (fun x => u x + v x) = fun x => (a+b-t)*L x := by
      funext x
      unfold u v
      split <;> ring
    rw [he]
    simp only [mean,mul_sum,mul_left_comm]
  have hf : μ.H f ≤ Real.log 2 := by simpa using μ.H_code f f (fun _ _ e => e)
  have hj : μ.H j ≤ μ.H k + Real.log 2 := (H_pair_le μ k f).trans (add_le_add le_rfl hf)
  have hc : μ.H c ≤ μ.H j + μ.H g := H_pair_le _ _ _
  linarith only [hsum,hj,hc,left,right,CE_side μ q j l,CE_side μ q c l]

end FixedSlices.Buckets
