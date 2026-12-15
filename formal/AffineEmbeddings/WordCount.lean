import AffineEmbeddings.Family

/-! There are only polynomially many different contraction ratios at bounded depth. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : A → Sim E} {X : Set E}

def short (A : Type*) [Fintype A] (n : ℕ) : Finset (List A) :=
  (range (n+1)).biUnion fun k => (univ : Finset (Fin k → A)).image List.ofFn

variable [Fintype A] {v : List A} {n : ℕ}

@[simp] lemma mem_short : v ∈ short A n ↔ v.length ≤ n := by
  rw [short,mem_biUnion]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  intro hv
  exact ⟨v.length,mem_range.mpr (Nat.lt_succ_of_le hv),
    mem_image.mpr ⟨v.get,mem_univ _,List.ofFn_get _⟩⟩

lemma card_short (A : Type*) [Fintype A] (n : ℕ) :
    #(short A n) ≤ (Fintype.card A+2)^(2*n+1) := by
  let c := Fintype.card A
  unfold short
  apply card_biUnion_le.trans
  have hb : ∀ k ∈ range (n+1), #((univ : Finset (Fin k → A)).image List.ofFn) ≤
      (c+2)^n := by
    intro k hk
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.le_add_right c 2) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hk)))
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [smul_eq_mul,card_range,show 2*n+1 = n+1+n by omega,pow_add]
  have hl : n + 1 ≤ (c+2)^(n+1) := by
    exact (show n+1 < 2^(n+1) from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  exact Nat.mul_le_mul_right _ hl

omit [Fintype A] in
lemma word_prod (φ : A → Sim E) (v : List A) :
    (word φ v).r = (v.map fun a => (φ a).r).prod := by
  induction v with
  | nil => simp
  | cons i v ih => simp [ih]

lemma images_le_of_refine {Ω U V : Type*} {s : Finset Ω} {f : Ω → U} {g : Ω → V}
    (h : ∀ i ∈ s, ∀ j ∈ s, f i = f j → g i = g j) :
    #(s.image g) ≤ #(s.image f) := by
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx⟩ := hs
    let k : U → Ω := fun y => if h : y ∈ s.image f then (mem_image.mp h).choose else x
    apply (card_le_card (t := (s.image f).image (g ∘ k)) ?_).trans card_image_le
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hm := mem_image_of_mem f hi
    have hk : k (f i) ∈ s ∧ f (k (f i)) = f i := by
      rw [show k (f i) = _ from dif_pos hm]
      exact (mem_image.mp hm).choose_spec
    exact mem_image.mpr ⟨_,hm,h _ hk.1 _ hi hk.2⟩
  simp [not_nonempty_iff_eq_empty.mp hs]

lemma card_rates (φ : A → Sim E) (n : ℕ) :
    #((short A n).image fun v => (word φ v).r) ≤ (n+1)^Fintype.card A := by
  let f : List A → A → Fin (n+1) := fun u i =>
    ⟨min (u.count i) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hf : ∀ u ∈ short A n, ∀ i, (f u i).val = u.count i := by
    intro u hu i
    exact min_eq_left (List.count_le_length.trans (mem_short.mp hu))
  have hh : ∀ u ∈ short A n, ∀ v ∈ short A n, f u = f v → (word φ u).r = (word φ v).r := by
    intro u hu v hv h
    rw [word_prod,word_prod]
    exact (List.Perm.map _ (List.perm_iff_count.mpr (fun i =>
      by rw [← hf u hu,← hf v hv,h]))).prod_eq
  exact (images_le_of_refine hh).trans ((card_le_univ _).trans_eq
    (by rw [Fintype.card_fun,Fintype.card_fin]))

end AffineEmbeddings
