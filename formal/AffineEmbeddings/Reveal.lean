import AffineEmbeddings.Average

/-! An information increment costs at most the log of the local number of alternatives. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {Ω I V U : Type*} {S : Finset Ω} {I₀ : Finset I}

open AdditiveGrowth

def entropy (S : Finset Ω) (f : Ω → V) : ℝ := av S (cost S f)

def reveal (S : Finset Ω) (f : Ω → V) (g : Ω → U) (x : Ω) : ℝ :=
  Real.log #((fibre S f (f x)).image g)

lemma cost_nonneg {f : Ω → V} {x : Ω} (hx : x ∈ S) : 0 ≤ cost S f x := by
  apply Real.log_nonneg
  apply (one_le_div (pos_count (mem_image_of_mem f hx))).mpr
  unfold count fibre
  exact_mod_cast card_filter_le _ _

lemma entropy_nonneg (S : Finset Ω) (f : Ω → V) : 0 ≤ entropy S f :=
  av_nonneg fun _ hx => cost_nonneg hx

lemma entropy_upper (hs : S.Nonempty) (f : Ω → V) :
    entropy S f ≤ Real.log #(S.image f) := by
  have hp : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr hs
  unfold entropy av
  rw [div_le_iff₀ hp,mul_comm]
  exact score_upper hs f

lemma entropy_le_log (hs : S.Nonempty) (f : Ω → V) :
    entropy S f ≤ Real.log #S := by
  apply (entropy_upper hs f).trans
  exact Real.log_le_log (by exact_mod_cast card_pos.mpr (hs.image f))
    (by exact_mod_cast card_image_le)

lemma entropy_lower (hs : S.Nonempty) {f : Ω → V} {B : ℕ}
    (hb : ∀ x ∈ S, #(fibre S f (f x)) ≤ B) :
    Real.log #S - Real.log B ≤ entropy S f := by
  apply le_av hs
  intro x hx
  have hp : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hc := pos_count (mem_image_of_mem f hx)
  rw [cost,Real.log_div hp.ne' hc.ne']
  exact sub_le_sub_left (Real.log_le_log hc (by unfold count; exact_mod_cast hb x hx)) _

lemma entropy_inj (hs : S.Nonempty) {f : Ω → V} (hi : Set.InjOn f S) :
    entropy S f = Real.log #S := by
  have hb (x : Ω) (_hx : x ∈ S) : #(fibre S f (f x)) ≤ 1 := by
    rw [card_le_one]
    intro y hy z hz
    exact hi (mem_filter.mp hy).1 (mem_filter.mp hz).1
      ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  exact le_antisymm (entropy_le_log hs _) (by simpa using entropy_lower hs hb)

lemma cost_lt_of_split (hs : S.Nonempty) (f : Ω → V) (g : Ω → U)
    {x : Ω} (hx : x ∈ S) :
    cost S g x - cost S f x ≤ cost (fibre S f (f x)) g x := by
  have h₀ : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr hs
  have h₁ := pos_count (mem_image_of_mem f hx)
  have h₂ := pos_count (mem_image_of_mem g hx)
  have hmem : x ∈ fibre S f (f x) := mem_filter.mpr ⟨hx,rfl⟩
  have h₃ := pos_count (mem_image_of_mem g hmem)
  have hh : count (fibre S f (f x)) g (g x) ≤ count S g (g x) := by
    unfold count
    apply Nat.cast_le.mpr
    exact card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
      (mem_filter.mp h).2⟩
  have ht : (#(fibre S f (f x)):ℝ) = count S f (f x) := rfl
  rw [cost,cost,cost,ht,Real.log_div h₀.ne' h₂.ne',Real.log_div h₀.ne' h₁.ne',
    Real.log_div h₁.ne' h₃.ne']
  linarith only [Real.log_le_log h₃ hh]

lemma entropy_diff_le_reveal (hs : S.Nonempty) (f : Ω → V) (g : Ω → U) :
    entropy S g - entropy S f ≤ av S (reveal S f g) := by
  unfold entropy
  rw [← av_sub,av,av]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hm : ∀ x ∈ S, f x ∈ S.image f := fun _ hx => mem_image_of_mem f hx
  rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum ?_
  intro v hv
  let T := fibre S f v
  have hT : T.Nonempty := by
    obtain ⟨x,hx,he⟩ := mem_image.mp hv
    exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  calc
    _ ≤ score T g := by
      refine sum_le_sum ?_
      intro x hx
      have hz : f x = v := (mem_filter.mp hx).2
      have h := cost_lt_of_split hs f g (mem_filter.mp hx).1
      rw [hz] at h
      exact h
    _ ≤ _ := by
      apply (score_upper hT g).trans_eq
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl ?_
      intro x hx
      rw [reveal, (mem_filter.mp hx).2]

end AffineEmbeddings
