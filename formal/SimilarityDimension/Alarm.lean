import SimilarityDimension.Crossings

/-! A stopping-position test reads only the words immediately before its first backward clock crossing. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {b m₀ : ℕ} {w z : List A}

abbrev Check (A : Type*) (n b : ℕ) := W A n → W A b → List A → Prop

def segment (v : W A n) (u : W A b) (w : List A) := (List.ofFn v ++ List.ofFn u) ++ w

def alarm (H : Check A n b) (a : ℝ) (z : List A) :=
  ∃ v u w, D.Crossing a w ∧ segment v u w <:+ z ∧ H v u w

def gap (n b : ℕ) := ((n:ℝ)+b+1)*D.high

omit [Fintype A] in
lemma segment_suffix (v : W A n) (u : W A b) (w : List A) : w <:+ segment v u w :=
  List.suffix_append _ _

lemma segment_length (v : W A n) (u : W A b) (w : List A) (ht : 0 < t)
    (h : D.Crossing t w) : D.elapsed (segment v u w) < t+D.gap n b := by
  rw [segment,elapsed_cat,elapsed_cat,elapsed_word,elapsed_word,gap]
  linarith [D.le_high v,D.le_high u,D.cross_upper ht h]

lemma alarm_exact (H : Check A n b) (v : W A n) (u : W A b)
    (h : D.Crossing t w) (e : segment v u w <:+ z) :
    D.alarm H t z ↔ H v u w := by
  refine ⟨?_,fun he => ⟨v,u,w,h,e,he⟩⟩
  rintro ⟨v',u',w',h',e',he⟩
  have heq := D.cross_unique ((segment_suffix _ _ _).trans e')
    ((segment_suffix _ _ _).trans e) h' h
  subst w'
  have hs := List.suffix_of_suffix_length_le e' e (by simp [segment])
  have he₁ := hs.eq_of_length_le (by simp [segment])
  have hp := List.append_inj (List.append_cancel_right he₁) (by simp)
  rwa [←List.ofFn_injective hp.1,←List.ofFn_injective hp.2]

lemma alarm_local (H : Check A n b) (ht : 0 < t) (h : t+D.gap n b ≤ D.elapsed w)
    (he : w <:+ z) : D.alarm H t z ↔ D.alarm H t w := by
  constructor
  · rintro ⟨v,u,y,hc,hy,hv⟩
    refine ⟨v,u,y,hc,?_,hv⟩
    rcases List.suffix_or_suffix_of_suffix hy he with e|e
    · exact e
    exact ((D.segment_length v u y ht hc).not_ge (h.trans (D.elapsed_mono e))).elim
  rintro ⟨v,u,y,hc,hy,hv⟩
  exact ⟨v,u,y,hc,hy.trans he,hv⟩

def LocalAt (P : List A → Prop) (t : ℝ) :=
  ∀ w z, D.Crossing t w → w <:+ z → (P z ↔ P w)

def alarms (H : ℕ → Check A n b) (clock : ℕ → ℝ) (S : Finset ℕ) (z : List A) :=
  ∃ i ∈ S, D.alarm (H i) (clock i) z

lemma alarms_local (H : ℕ → Check A n b) (clock : ℕ → ℝ) (S : Finset ℕ)
    (h : ∀ i ∈ S, 0 < clock i ∧ clock i + D.gap n b ≤ t) :
    D.LocalAt (D.alarms H clock S) t := by
  intro w z hw hz
  exact exists_congr fun i => and_congr_right fun hi =>
    D.alarm_local _ (h i hi).1 ((h i hi).2.trans hw.1) hz

end SIFS

end SimilarityDimension
