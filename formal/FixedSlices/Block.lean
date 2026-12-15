import SimilarityDimension.QuotientEntropy

/-! Positive block laws with a side message certifying lossless parsing. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

structure Block (A B : Type u) [Fintype B] where
  μ : Law B
  pos : ∀ x, 0 < μ.p x
  word : B → List A
  Tag : Type u
  tag : B → Tag
  size : ∀ x y, tag x = tag y → (word x).length = (word y).length
  decode : ∀ x y, tag x = tag y → word x = word y → x = y

namespace Block
variable (p : Block A B) (q : Block A C)

def plus : Block A (B × C) where
  μ := indep p.μ q.μ
  pos := fun x => mul_pos (p.pos x.1) (q.pos x.2)
  word := fun x => p.word x.1 ++ q.word x.2
  Tag := p.Tag × q.Tag
  tag := fun x => (p.tag x.1,q.tag x.2)
  size := fun x y h => by
    rw [List.length_append,List.length_append,p.size _ _ (Prod.mk.inj h).1,
      q.size _ _ (Prod.mk.inj h).2]
  decode := by
    rintro x y h e
    obtain ⟨a,b⟩ := Prod.mk.inj h
    obtain ⟨h₁,h₂⟩ := List.append_inj e (p.size _ _ a)
    exact Prod.ext (p.decode _ _ a h₁) (q.decode _ _ b h₂)

lemma flat_size (x y : List B) (h : x.map p.tag = y.map p.tag) :
    (x.flatMap p.word).length = (y.flatMap p.word).length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons x xs ih =>
    cases y with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [List.flatMap_cons,List.length_append,p.size x y h.1,ih ys h.2]

lemma flat_decode (x y : List B) (h : x.map p.tag = y.map p.tag)
    (e : x.flatMap p.word = y.flatMap p.word) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons x xs ih =>
    cases y with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [List.flatMap_cons,List.flatMap_cons] at e
      obtain ⟨h₁,h₂⟩ := List.append_inj e (p.size x y h.1)
      rw [p.decode x y h.1 h₁,ih ys h.2 h₂]

def multi (n : ℕ) : Block A (W B n) where
  μ := words p.μ n
  pos := words_pos p.μ p.pos
  word := fun x => (List.ofFn x).flatMap p.word
  Tag := List p.Tag
  tag := fun x => (List.ofFn x).map p.tag
  size := fun _ _ h => p.flat_size _ _ h
  decode := fun _ _ h e => List.ofFn_injective (p.flat_decode _ _ h e)

def credit := p.μ.H id - p.μ.H p.tag

lemma credit_nn : 0 ≤ p.credit :=
  sub_nonneg.mpr (p.μ.H_mono _ _ fun _ _ e => congrArg p.tag e)

lemma credit_plus : (p.plus q).credit = p.credit + q.credit := by
  change (indep p.μ q.μ).H (fun x => (id x.1,id x.2)) -
    (indep p.μ q.μ).H (fun x => (p.tag x.1,q.tag x.2)) = _
  rw [H_indep,H_indep,credit,credit]
  ring

lemma msg_cost (n : ℕ) : (p.multi n).μ.H (p.multi n).tag ≤ n*p.μ.H p.tag := by
  induction n with
  | zero =>
    have e : (p.multi 0).tag = fun _ => [] := by ext; simp [multi]
    rw [e,H_const,Nat.cast_zero,zero_mul]
  | succ n ih =>
    change (words p.μ (n+1)).H _ ≤ _
    rw [←(maps_cat p.μ n 1).entropy (p.multi (n+1)).tag]
    have he := H_indep (words p.μ n) (words p.μ 1) (p.multi n).tag
      (fun x => p.tag (x 0))
    rw [(maps_entry p.μ (0:Fin 1)).entropy p.tag] at he
    refine ((indep (words p.μ n) (words p.μ 1)).H_mono _ _ ?_).trans
      (he.trans_le ?_)
    · rintro x y h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      simp only [multi,cat,List.ofFn_fin_append,List.map_append] at h₁ ⊢
      rw [h₁]
      simp [List.ofFn_succ,h₂]
    · change (words p.μ n).H _ ≤ _ at ih
      push_cast
      linarith

lemma credit_multi (n : ℕ) : n*p.credit ≤ (p.multi n).credit := by
  change n*(p.μ.H id - p.μ.H p.tag) ≤
    (words p.μ n).H id - (p.multi n).μ.H (p.multi n).tag
  rw [words_H p.μ p.pos,mul_sub]
  exact sub_le_sub le_rfl (p.msg_cost n)

end Block
end FixedSlices
