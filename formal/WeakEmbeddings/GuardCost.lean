import WeakEmbeddings.RichBlock

/-! Two consecutive test blocks and a partially qualified prefix alphabet. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings


open AdditiveGrowth
variable {T i n d W : ℕ} {A : Type*} {g : Bits T → A} {x : Bits T}

lemma pair_average (f : Bits n → Bits d → ℝ) :
    av univ (fun v : Bits (n+d) => f (block v 0 n) (block v n d)) =
      av univ (fun u => av univ (f u)) := by
  rw [resample (show n+d ≤ n+d by rfl)]
  simp_rw [block_edit _ _ (show n+d ≤ n+d by rfl)]
  have h (v : Bits (n+d)) (w : Bits d) : block (edit v n w) 0 n = block v 0 n :=
    List.ofFn_injective (frag_away v w (Or.inl (show 0+n ≤ n by simp)))
  simp_rw [h]
  exact average_block (by omega) (fun u => av univ (f u))

lemma subblocks (y : Bits T) (_hi : i+n+d ≤ T) :
    block (block y i (n+d)) 0 n = block y i n ∧
      block (block y i (n+d)) n d = block y (i+n) d := by
  constructor
  · funext j
    simp only [block,letter,Nat.zero_add,dif_pos (by omega : j.val < n+d)]
  funext j
  simp only [block,letter,dif_pos (by omega : n+j.val < n+d),← Nat.add_assoc]

lemma Ready.pair (h : Ready i W g x) (hw : n+d ≤ W) (hi : i+W ≤ T)
    {p : Bits T → ℝ} {q : Bits n → Bits d → ℝ}
    (hq : ∀ u v, 0 ≤ q u v)
    (hcost : ∀ y, key i g y = key i g x → q (block y i n) (block y (i+n) d) ≤ p y) :
    av univ (fun u => av univ (q u)) / 2 ≤ av (fibre univ (key i g) (key i g x)) p := by
  rw [← pair_average q]
  apply h.lower hw (fun _ => hq _ _)
  intro y hy
  obtain ⟨he,he'⟩ := subblocks y (by omega : i+n+d ≤ T)
  rw [he,he']
  exact hcost y hy

lemma Ready.partial (h : Ready i W g x) (hw : n+d ≤ W) (hi : i+W ≤ T)
    {p : Bits T → ℝ} {q : Bits n → Bits d → ℝ} {U : Finset (Bits n)}
    (hm : 2^n ≤ 2*#U) (hp : ∀ y, 0 ≤ p y) (hq : ∀ u v, 0 ≤ q u v)
    (hcost : ∀ y, key i g y = key i g x → block y i n ∈ U →
      q (block y i n) (block y (i+n) d) ≤ p y) :
    av U (fun u => av univ (q u)) ≤ 4 * av (fibre univ (key i g) (key i g x)) p := by
  let f (u : Bits n) (v : Bits d) := if u ∈ U then q u v else 0
  have hf (u : Bits n) (v : Bits d) : 0 ≤ f u v := by
    unfold f;split;exact hq _ _;exact le_rfl
  have hh : av univ (fun u => av univ (f u)) / 2 ≤ av (fibre univ (key i g) (key i g x)) p := by
    apply h.pair hw hi hf
    intro y hy
    unfold f;split
    · exact hcost y hy (by assumption)
    exact hp _
  have hc : (#(univ : Finset (Bits n)):ℝ) ≤ 2*#U := by rw [bits_card]; exact_mod_cast hm
  have hu : 0 < (#U:ℝ) := by linarith only [hc,real_card_pos (univ_nonempty (α:=Bits n))]
  have he : ∑ u ∈ U, av univ (q u) ≤ ∑ u, av univ (f u) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun u _ _ => av_nonneg (fun v _ => hf u v)))
    exact sum_le_sum (fun u hu => by simp [f,hu])
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [av,av]
  have hm' : (0:ℝ) ≤ ∑ u, av univ (f u) :=
    sum_nonneg fun u _ => av_nonneg fun v _ => hf u v
  have hp' := real_card_pos (univ_nonempty (α:=Bits n))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right he hp'.le,mul_le_mul_of_nonneg_right hc hm']

end WeakEmbeddings
