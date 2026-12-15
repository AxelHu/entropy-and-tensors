import AffineEmbeddings.Reveal
import AffineEmbeddings.Pulse

/-! Integration on finite fibres, including functions of the class itself. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

open AdditiveGrowth
variable {Ω A B : Type*} {S : Finset Ω} {f : Ω → A} {a : A} {x : Ω}

lemma in_class (hx : x ∈ S) (f : Ω → A) : x ∈ fibre S f (f x) :=
  mem_filter.mpr ⟨hx,rfl⟩

lemma fibre_ne (ha : a ∈ S.image f) : (fibre S f a).Nonempty :=
  card_pos.mp (by exact_mod_cast (show 0 < (#(fibre S f a):ℝ) from pos_count ha))

lemma on_cells (f : Ω → A) {p q : Ω → ℝ}
    (h : ∀ a ∈ S.image f, av (fibre S f a) p ≤ av (fibre S f a) q) :
    av S p ≤ av S q := by
  have hm : ∀ x ∈ S, f x ∈ S.image f := fun _ hx => mem_image_of_mem f hx
  rw [av,av,← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro a ha
  exact (div_le_div_iff_of_pos_right (pos_count ha)).mp (h a ha)

lemma on_representatives (f : Ω → A) {p q : Ω → ℝ}
    (h : ∀ x ∈ S, av (fibre S f (f x)) p ≤ av (fibre S f (f x)) q) :
    av S p ≤ av S q := by
  apply on_cells f
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact h x hx

lemma localize (S : Finset Ω) (f : Ω → A) (p : Ω → ℝ) :
    av S p = av S (fun x => av (fibre S f (f x)) p) := by
  have he (a) (ha : a ∈ S.image f) :
      av (fibre S f a) (fun x => av (fibre S f (f x)) p) = av (fibre S f a) p := by
    apply Eq.trans _ (av_const (fibre_ne ha) _)
    exact av_congr fun x hx => by rw [(mem_filter.mp hx).2]
  exact le_antisymm (on_cells f fun a ha => (he a ha).ge) (on_cells f fun a ha => (he a ha).le)

lemma av_pulse (S : Finset Ω) (P : Ω → Prop) :
    av S (fun x => pulse (P x)) = (#(S.filter P):ℝ)/#S := by
  rw [av]
  simp only [pulse,sum_boole]

lemma split_label (S : Finset Ω) (f : Ω → A) (g : Ω → B) (a : A) (b : B) :
    fibre S (fun x => (f x,g x)) (a,b) = fibre (fibre S f a) g b := by
  ext x
  simp only [fibre,mem_filter,Prod.mk.injEq,and_assoc]

lemma cost_split (hx : x ∈ S) (f : Ω → A) (g : Ω → B) :
    cost S (fun x => (f x,g x)) x =
      cost S f x + cost (fibre S f (f x)) g x := by
  have hs : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have hp := pos_count (mem_image_of_mem f hx)
  have hq := pos_count (mem_image_of_mem g (in_class hx f))
  have he : count S (fun x => (f x,g x)) (f x,g x) = count (fibre S f (f x)) g (g x) := by
    rw [count,split_label]; rfl
  rw [cost,cost,cost,he,Real.log_div hs.ne' hq.ne',Real.log_div hs.ne' hp.ne',
    show (#(fibre S f (f x)):ℝ) = count S f (f x) from rfl,Real.log_div hp.ne' hq.ne']
  ring

end WeakEmbeddings
