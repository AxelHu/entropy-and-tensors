import SecretForcing.Original

/-! # The access tests used by the forcing argument -/
namespace SecretForcing.Thirty
open RankGap RankGap.Point Label Form

variable {S U : Set Label} {f : Form} {i : Point}

lemma Free.down (h : Free S) (hu : U ⊆ S) : Free U := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun l hl => hx l (hu hl)⟩

lemma Knows.attach (h : Knows S f) (hs : Free S) : Free (Y f ∪ S) := by
  obtain ⟨x,hx⟩ := hs
  refine ⟨x, fun l hl => hl.elim ?_ (hx l)⟩
  rintro (rfl : l = plain f)
  simp [value,bias,h x hx]

lemma Knows.read (h : Knows S f) : ¬Free (S ∪ T f) := by
  rintro ⟨x,hx⟩
  have he : eval f x = 0 := h _ (fun l hl => hx l (Or.inl hl))
  have ht : eval f x + 2 = 0 := hx (twist f) (Or.inr rfl)
  rw [he] at ht
  exact (show (0:R)+2 ≠ 0 by decide) ht

lemma Knows.parent (h : Knows S (upper i)) : Knows S (lower (Thirty.parent i)) := by
  intro x hx
  rw [doubled,h x hx,mul_zero]

lemma Knows.larger (h : Knows S f) (hs : S ⊆ U) : Knows U f :=
  fun x hx => h x (fun l hl => hx l (hs hl))

lemma plain_knows (f : Form) : Knows (Y f) f := by
  intro x hx
  simpa [value,bias] using hx (plain f) rfl

lemma twist_knows (i : Point) : Knows (T (upper i)) (lower (parent i)) := by
  intro x hx
  have he : eval (upper i) x + 2 = 0 := hx (twist (upper i)) rfl
  rw [doubled]
  exact (by decide +kernel : ∀ a : R, a + 2 = 0 → 2*a = 0) _ he

lemma Neutral.extend (h : Neutral S) (hn : ¬Knows S f) : Free (S ∪ T f) := by
  unfold Knows at hn
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  have hz : ∃ y : Sample, (∀ l ∈ S, value l y + bias l = 0) ∧ eval f y + 2 = 0 := by
    by_cases hb : eval f x + 2 = 0
    · exact ⟨x,hx,hb⟩
    · refine ⟨x+x, ?_, ?_⟩
      · intro l hl
        have e := hx l hl
        simp only [h l hl,add_zero] at e
        rw [vadd,h l hl,e,add_zero,add_zero]
      · rw [ev_add]
        exact (by decide +kernel : ∀ a : R, a ≠ 0 → a+2 ≠ 0 → a+a+2 = 0) _ he hb
  obtain ⟨y,hy,hz⟩ := hz
  refine ⟨y, fun l hl => hl.elim (hy l) ?_⟩
  rintro (rfl : l = twist f)
  exact hz

lemma Neutral.with_parent (h : Neutral S) (hn : ¬Knows S (upper i)) :
    Free (T (upper i) ∪ (Y (lower (parent i)) ∪ S)) := by
  have hs := h.extend hn
  have hp := (twist_knows i).larger (Set.subset_union_right (s := S))
  exact (hp.attach hs).down (by tauto_set)

end SecretForcing.Thirty
