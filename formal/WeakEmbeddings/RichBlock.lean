import WeakEmbeddings.Spot

/-! Uniform lower sampling and prescribed continuations on a ready posterior class. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

open AdditiveGrowth
variable {Ω A B : Type*} {S : Finset Ω} {V : Finset A}
  {f : Ω → A}

lemma Rich.witness (h : Rich S f V) (hs : S.Nonempty) {a : A} (ha : a ∈ V) :
    ∃ x ∈ S, f x = a := by
  have hp := (div_pos (real_card_pos hs) (mul_pos (show (0:ℝ)<2 by norm_num)
      (real_card_pos (show V.Nonempty from ⟨a,ha⟩)))).trans_le (h a ha)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(fibre S f a) by unfold count at hp; exact_mod_cast hp)
  exact ⟨x,class_spec.mp hx⟩

lemma Rich.lower (h : Rich S f V) (hs : S.Nonempty) {p : Ω → ℝ} {q : A → ℝ}
    (hf : ∀ x ∈ S, f x ∈ V) (hq : ∀ a ∈ V, 0 ≤ q a)
    (hcost : ∀ x ∈ S, q (f x) ≤ p x) :
    av V q / 2 ≤ av S p := by
  have hx : V.Nonempty := by obtain ⟨x,hx⟩ := hs; exact ⟨_,hf x hx⟩
  have hv := real_card_pos hx
  have hS := real_card_pos hs
  unfold av
  rw [le_div_iff₀ hS]
  rw [← sum_fiberwise_of_maps_to hf p]
  calc
    _ = ∑ a ∈ V, (#S:ℝ) / (2*#V) * q a := by rw [← mul_sum]; field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      apply (mul_le_mul_of_nonneg_right (h a ha) (hq a ha)).trans
      change (#(fibre S f a):ℝ) * q a ≤ _
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun x hx => ?_
      simpa only [(class_spec.mp hx).2] using hcost x (class_spec.mp hx).1

variable {T i W w : ℕ} {g : Bits T → A} {x : Bits T}

lemma average_block (h : i+w ≤ T) (q : Bits w → ℝ) :
    av univ (fun x : Bits T => q (block x i w)) = av univ q := by
  rw [resample h]
  simp_rw [block_edit _ _ h]
  exact av_const univ_nonempty _

lemma Ready.lower (h : Ready i W g x) (hw : w ≤ W)
    {p : Bits T → ℝ} {q : Bits w → ℝ} (hq : ∀ u, 0 ≤ q u)
    (hcost : ∀ y, key i g y = key i g x → q (block y i w) ≤ p y) :
    av univ q / 2 ≤ av (fibre univ (key i g) (key i g x)) p := by
  rw [← average_block (i:=0) (T:=W) (by omega) q]
  apply Rich.lower h ⟨_,in_class (mem_univ x) _⟩ (fun _ _ => mem_univ _)
    (fun _ _ => hq _)
  intro y hy
  have he : block (block y i W) 0 w = block y i w := by
    funext j
    have hj : j.val < W := j.isLt.trans_le hw
    simp only [block,letter,Nat.zero_add,dif_pos hj]
  rw [he]
  exact hcost y (class_spec.mp hy).2

lemma Ready.witness (h : Ready i W g x) (u : Bits W) :
    ∃ y, key i g y = key i g x ∧ block y i W = u := by
  obtain ⟨y,hy,he⟩ := Rich.witness h ⟨_,in_class (mem_univ x) _⟩ (mem_univ u)
  exact ⟨y,(class_spec.mp hy).2,he⟩

lemma Ready.congr (h : Ready i W g x) {y : Bits T} (he : key i g y = key i g x) :
    Ready i W g y := by
  rwa [Ready,he]

end WeakEmbeddings
