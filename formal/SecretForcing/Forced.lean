import SecretForcing.Rules

/-! # Quantitative rigidity of the neutral shares -/
namespace SecretForcing.Thirty
open RankGap RankGap.Point Label Form
noncomputable section

variable {r : Rank Label} {δ : ℝ} {S : Set Label} {i : Point} {f : Form}

structure Fit (r : Rank Label) (δ : ℝ) : Prop extends Access r, Caps r δ where
  nn : 0 ≤ δ

namespace Fit

lemma one (a : Fit r δ) (f : Form) : 1 ≤ r.h (Y f) :=
  (r.unit (a.hide (twist_free f)) (a.read (core f))).trans (r.bound _ _)

lemma low (a : Fit r δ) (hs : Free S) {j : Low} (hk : Knows S (lower j)) :
    r.c (Y (lower j)) S ≤ 2 * δ := by
  let f := lower j
  have e := r.step (Z := ∅) (X := S) (u := δ) (v := δ) (w := 0)
    (a.hide (by simpa using twist_free f)) (a.read (core f)) (a.read hk.read)
    (a.hide (by simpa using hk.attach hs)) (by simpa using a.plain f)
    (by simpa using a.twist f) (by simp)
  simpa [f,two_mul] using e

lemma upper_cap (a : Fit r δ) (i : Point) :
    r.c (Y (upper i)) (Y (lower (parent i))) ≤ 1 + 3*δ ∧
    r.c (T (upper i)) (Y (lower (parent i))) ≤ 1 + 3*δ := by
  have h := a.one (lower (parent i))
  have e := a.low (plain_neutral (upper i)).free (plain_knows _).parent
  have e' := a.low (twist_free (upper i)) (twist_knows _)
  have hy : r.h (Y (upper i)) ≤ 1 + 1 + δ := by
    simpa [cost,one_add_one_eq_two] using a.plain (upper i)
  have ha : r.h (T (upper i)) ≤ 1 + 1 + δ := by
    simpa [cost,one_add_one_eq_two] using a.twist (upper i)
  constructor
  · linarith only [r.cap hy h e]
  · linarith only [r.cap ha h e']

lemma high (a : Fit r δ) (hs : Free S) (hk : Knows S (upper i)) :
    r.c (Y (upper i)) S ≤ 8 * δ := by
  have hp := ((twist_knows i).attach (twist_free _)).down
    (show T (upper i) ∪ Y (lower (parent i)) ⊆ _ by tauto_set)
  have hx := hk.parent.attach hs
  have hy := (hk.larger (Set.subset_union_right (s := Y (lower (parent i))))).attach hx
  have b := a.upper_cap i
  linarith only [r.step (a.hide hp) (a.read (core _)) (a.read hk.read)
    (a.hide hy) b.1 b.2 (a.low hs hk.parent)]

lemma gain (a : Fit r δ) (hs : Neutral S) (hn : ¬Knows S f) : 1 ≤ r.c (Y f) S := by
  have h := a.hide (hs.extend hn)
  have g := a.read (core f)
  have t := r.unit h (r.recover Dlr
    (show Y f ∪ T f ⊆ Y f ∪ (S ∪ T f) by tauto_set) g)
  exact t.trans (r.anti _ Set.subset_union_left)

lemma both (a : Fit r δ) (hs : Neutral S) (hn : ¬Knows S (upper i))
    (hn' : ¬Knows S (lower (parent i))) : 2 - 2*δ ≤ r.c (Y (upper i)) S := by
  let Yp := Y (lower (parent i))
  let Yh := Y (upper i)
  have hp := a.hide (hs.with_parent hn)
  have h := r.unit hp (r.recover Dlr
    (show Yh ∪ T (upper i) ⊆ Yh ∪ (T (upper i) ∪ (Yp ∪ S)) by tauto_set)
    (a.read (core _)))
  have h1 : 1 ≤ r.c Yh (Yp ∪ S) := h.trans (r.anti _ Set.subset_union_right)
  have h2 : r.c Yp (Yh ∪ S) ≤ 2*δ :=
    (r.anti _ Set.subset_union_left).trans (a.low (plain_neutral _).free (plain_knows _).parent)
  have h3 : 1 ≤ r.c Yp S := a.gain hs hn'
  change 2 - _ ≤ r.c Yh S
  linarith only [h1,h2,h3,r.swap Yh Yp S]

end Fit

open Classical in
def digit (S : Set Label) (f : Form) : ℝ :=
  if Knows S f then 0 else match f with
  | lower _ => 1
  | upper i => if Knows S (lower (parent i)) then 1 else 2

theorem digit_bounds (a : Fit r δ) (hs : Neutral S) (f : Form) :
    digit S f - 2 * δ ≤ r.c (Y f) S ∧ r.c (Y f) S ≤ digit S f + 8 * δ := by
  have hδ := a.nn
  unfold digit
  split
  · rename_i hk
    have h := r.nn (Y f) S
    cases f with
    | upper i => constructor <;> linarith only [h,hδ,a.high hs.free hk]
    | lower i => constructor <;> linarith only [h,hδ,a.low hs.free hk]
  · rename_i hn
    have h := a.gain hs hn
    have g := (r.bound _ S).trans (a.plain f)
    cases f with
    | lower i =>
      simp only [cost] at g
      constructor <;> linarith
    | upper i =>
      simp only [cost] at g
      simp only
      split
      · rename_i hk
        have p := r.triangle (Y (lower (parent i))) (Y (upper i)) S
        constructor <;> linarith only [h,hδ,p,(a.upper_cap i).1,a.low hs.free hk]
      · rename_i ht
        constructor <;> linarith only [hδ,g,a.both hs hn ht]

theorem original_digit (hs : Neutral S) (f : Form) : original.c (Y f) S = digit S f := by
  have e := digit_bounds ⟨original_access, original_caps, le_rfl⟩ hs f
  exact le_antisymm (by simpa using e.2) (by simpa using e.1)

theorem comparison (a : Fit r δ) (hs : Neutral S) (f : Form) :
    original.c (Y f) S - 2 * δ ≤ r.c (Y f) S ∧ r.c (Y f) S ≤ original.c (Y f) S + 8 * δ :=
  (original_digit hs f).symm ▸ digit_bounds a hs f

end
end SecretForcing.Thirty
