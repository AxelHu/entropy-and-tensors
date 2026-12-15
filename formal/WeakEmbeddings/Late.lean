import WeakEmbeddings.Harvest

/-! Every retained terminal page can be used at any one of the nearby starts. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {R K z J t : ℕ} {δ : ℝ}
variable {L V : ℕ}

def Clear (l H W L t : ℕ) : Prop :=
  l ≤ t ∧ e.gap a t H l ∧ ∀ i ≤ t, t ≤ i+L → e.ready a i H W

def fog (l H W L V : ℕ) :=
  total (fun a t => pulse (¬ e.Clear a l H W L t)) V

lemma late_le (l H W L t : ℕ) :
    pulse (¬ e.Clear a l H W L t) ≤ pulse (t < l) + pulse (¬e.gap a t H l) +
    ∑ j ∈ range (L+1), pulse (j ≤ t ∧ ¬e.ready a (t-j) H W) := by
  apply le_trans (pulse_mono (q:= (t < l ∨ ¬e.gap a t H l) ∨
    ∃ j ∈ range (L+1), j ≤ t ∧ ¬e.ready a (t-j) H W) ?_)
  · apply pulse_union.trans
    apply add_le_add pulse_union
    let P (j : ℕ) := j ≤ t ∧ ¬e.ready a (t-j) H W
    by_cases h : ∃ j ∈ range (L+1), P j
    · obtain ⟨j,hj,hq⟩ := h
      refine le_trans ?_ (single_le_sum (f:=fun j => pulse (P j))
        (fun j _ => pulse_nonneg _) hj)
      change _ ≤ pulse (P j)
      rw [show pulse (P j) = 1 by simp [pulse,hq],pulse]
      split <;> norm_num
    rw [pulse,if_neg h]
    exact sum_nonneg fun _ _ => pulse_nonneg _
  intro h
  by_contra! h'
  exact h ⟨h'.1.1,h'.1.2,fun i hi hi' => by
    have hh := h'.2 (t-i) (mem_range.mpr (by omega)) (by omega)
    rwa [Nat.sub_sub_self hi] at hh⟩

lemma backward_price {V : ℕ} (P : ℕ → Prop) (j : ℕ) :
    (∑ t ∈ range V, pulse (j ≤ t ∧ P (t-j))) ≤ ∑ i ∈ range V, pulse (P i) := by
  apply le_trans (trunc_sum (fun t => pulse (j ≤ t ∧ P (t-j)))
    (fun _ => pulse_nonneg _) (by omega : V ≤ j+V))
  rw [sum_range_add]
  simp only [Nat.le_add_right,Nat.add_sub_cancel_left,true_and]
  rw [sum_eq_zero (s:=range j) (fun k hk => by
    simp only [pulse,not_le.mpr (mem_range.mp hk),false_and,if_false]),zero_add]

lemma fog_le (hv : V ≤ T-W) (l H L : ℕ) :
    e.fog l H W L V ≤ (l:ℝ) + e.misses H l + ((L:ℝ)+1)*e.lacks H W := by
  unfold fog misses lacks total
  rw [← av_sum,← av_sum,← av_sum,← av_mul,← av_const (pages e) (l:ℝ),← av_add,← av_add]
  apply av_le
  intro a _
  apply le_trans (sum_le_sum (fun t _ => e.late_le a l H W L t))
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=range V) (t:=range (L+1))]
  apply add_le_add (add_le_add (early_sum V l)
    (trunc_sum _ (fun _ => pulse_nonneg _) (by omega)))
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← card_range (L+1),← nsmul_eq_mul,← sum_const,card_range]
  apply sum_le_sum
  intro j _
  exact (backward_price (fun i => ¬ e.ready a i H W) j).trans
    (trunc_sum _ (fun _ => pulse_nonneg _) hv)

end Book
end World
end WeakEmbeddings
