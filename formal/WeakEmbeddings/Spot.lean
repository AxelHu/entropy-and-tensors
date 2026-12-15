import WeakEmbeddings.Prefix
import WeakEmbeddings.Tariff

/-! Readiness to prescribe a future block is paid for by a drop of old conditional entropy. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

open AdditiveGrowth
variable {Ω A B : Type*} {S : Finset Ω} {V : Finset A}

lemma class_spec {f : Ω → A} {x : Ω} {a : A} :
    x ∈ fibre S f a ↔ x ∈ S ∧ f x = a := mem_filter

def fine (N : ℕ) : ℝ := (1-Real.log 2)/(2*N)

lemma fine_pos {N : ℕ} (h : 0 < N) : 0 < fine N := by
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
    linarith
  exact div_pos (sub_pos.mpr hlog) (by positivity)

lemma rich_bound (hs : S.Nonempty) {g : Ω → A} (h : ∀ x ∈ S, g x ∈ V) :
    entropy S g + fine #V * pulse (¬ Rich S g V) ≤ Real.log #V := by
  by_cases he : Rich S g V
  · rw [pulse,if_neg (not_not.mpr he),mul_zero,add_zero]
    apply (entropy_upper hs g).trans
    exact Real.log_le_log (real_card_pos (hs.image g))
      (Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr h)))
  rw [pulse,if_pos he,mul_one]
  exact poor_fee hs h he

lemma conditional_fee (f : Ω → B) {g : Ω → A} (hs : S.Nonempty) (h : ∀ x ∈ S, g x ∈ V) :
    av S (fun x => cost (fibre S f (f x)) g x) +
       fine #V * av S (fun x => pulse (¬ Rich (fibre S f (f x)) g V))
    ≤ Real.log #V := by
  rw [← av_mul,← av_add]
  apply le_trans _ (av_const hs (Real.log #V)).le
  apply on_cells f
  intro a ha
  have hn := fibre_ne ha
  rw [av_const hn]
  apply le_trans _ (rich_bound hn (g:=g) (fun x hx => h x (mem_filter.mp hx).1))
  change _ ≤ av (fibre S f a) (cost (fibre S f a) g) + _
  rw [← av_const hn (fine #V * _), ← av_add]
  apply av_le
  intro x hx
  rw [(mem_filter.mp hx).2]

variable {T i W : ℕ}

def Ready (i W : ℕ) (g : Bits T → A) (x : Bits T) : Prop :=
  Rich (fibre univ (key i g) (key i g x)) (fun y => block y i W) univ

lemma ready_deficit (h : i+W ≤ T) (g : Bits T → A) :
    fine (2^W) * av univ (fun x => pulse (¬ Ready i W g x)) ≤
      av univ (surprise i g) - av univ (surprise (i+W) g) := by
  have hh := conditional_fee (key i g) (g:=fun y => block y i W) univ_nonempty
    (fun _ _ => mem_univ _)
  simp_rw [label_step h] at hh
  rw [av_sub,av_add,av_const univ_nonempty,bits_card,Nat.cast_pow,Nat.cast_ofNat] at hh
  unfold Ready
  linarith only [hh]

lemma surprise_upper {M : ℕ} (i : ℕ) (g : Bits T → A)
    (h : ∀ x : Bits T, #((fibre univ (pre i) (pre i x)).image g) ≤ M) :
    av univ (surprise i g) ≤ Real.log M := by
  apply le_trans _ (av_const (univ_nonempty (α:=Bits T)) (Real.log M)).le
  apply on_representatives (pre i)
  intro x hx
  have hn := show (fibre univ (pre i) (pre i x)).Nonempty from ⟨x,in_class hx _⟩
  rw [av_const hn]
  apply le_trans _ ((entropy_upper hn g).trans (Real.log_le_log
    (real_card_pos (hn.image g)) (Nat.cast_le.mpr (h x))))
  exact av_le fun y hy => by rw [surprise,(class_spec.mp hy).2]

end WeakEmbeddings
