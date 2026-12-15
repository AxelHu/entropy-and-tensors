import AffineEmbeddings.Direction

/-! Finite self-similar systems and quantitative first generation separation. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : A → Sim E} {X : Set E}

structure Attr (φ : A → Sim E) (X : Set E) : Prop where
  cp : IsCompact X
  ne : X.Nonempty
  lt : ∀ i, (φ i).r < 1
  maps : ∀ i, Set.MapsTo (φ i).act X X
  cover : ∀ x ∈ X, ∃ i, ∃ y ∈ X, (φ i).act y = x

def Separate (φ : A → Sim E) (X : Set E) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ X, ∀ y ∈ X, (φ i).act x ≠ (φ j).act y

def Gap (φ : A → Sim E) (X : Set E) (g : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ X, ∀ y ∈ X, g ≤ dist ((φ i).act x) ((φ j).act y)

variable {u v : List A} {x y : E} {g : ℝ}

lemma Attr.letters (h : Attr φ X) : Nonempty A := by
  obtain ⟨x,hx⟩ := h.ne
  obtain ⟨a,_⟩ := h.cover x hx
  exact ⟨a⟩

lemma Attr.maps_word (h : Attr φ X) (u : List A) :
    Set.MapsTo (word φ u).act X X := word_maps φ h.maps u

lemma Attr.bds (h : Attr φ X) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D := by
  obtain ⟨D,hD,hb⟩ := (Metric.isBounded_iff_exists_ge 1).mp h.cp.isBounded
  exact ⟨D,hD,fun _ hx _ hy => hb hx hy⟩

lemma Attr.ratios [Fintype A] (h : Attr φ X) :
    ∃ l u : ℝ, 0 < l ∧ u < 1 ∧ ∀ i, l ≤ (φ i).r ∧ (φ i).r ≤ u := by
  have := h.letters
  obtain ⟨i,_,hi⟩ := univ.exists_min_image (fun a => (φ a).r) univ_nonempty
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun a => (φ a).r) univ_nonempty
  exact ⟨_,_,(φ i).pos,h.lt j,fun a => ⟨hi a (mem_univ _),hj a (mem_univ _)⟩⟩

lemma Separate.sep_word (h : Separate φ X) (hc : Attr φ X) (hl : u.length = v.length)
    (hne : u ≠ v) (hx : x ∈ X) (hy : y ∈ X) :
    (word φ u).act x ≠ (word φ v).act y := by
  induction u generalizing v with
  | nil => exact (hne (List.length_eq_zero_iff.mp hl.symm).symm).elim
  | cons i u ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [word_act_cons]
      by_cases he : i = j
      · subst j
        exact fun H => ih hl (by simpa using hne) ((φ i).inj H)
      exact h i j he _ (hc.maps_word u hx) _ (hc.maps_word v hy)

lemma Separate.gap [Fintype A] (h : Separate φ X) (hc : Attr φ X) :
    ∃ g : ℝ, 0 < g ∧ Gap φ X g := by
  have conn (i j : A) : ∃ e : ℝ, 0 < e ∧ (i ≠ j →
      ∀ x ∈ X, ∀ y ∈ X, e ≤ dist ((φ i).act x) ((φ j).act y)) := by
    by_cases he : i = j
    · exact ⟨1,one_pos,fun h' => (h' he).elim⟩
    let f : E × E → ℝ := fun p => dist ((φ i).act p.1) ((φ j).act p.2)
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (hc.cp.prod hc.cp).exists_isMinOn (hc.ne.prod hc.ne)
      (show Continuous f by unfold f; fun_prop).continuousOn
    exact ⟨_,dist_pos.mpr (h i j he x hx y hy),fun _ z hz w hw => hm
      (show (z,w) ∈ X ×ˢ X from ⟨hz,hw⟩)⟩
  choose e ep ed using conn
  have := hc.letters
  obtain ⟨⟨i,j⟩,_,hm⟩ := univ.exists_min_image (fun z : A × A => e z.1 z.2) univ_nonempty
  refine ⟨e i j,ep i j,?_⟩
  exact fun a b he x hx y hy => (hm (a,b) (mem_univ _)).trans (ed a b he x hx y hy)

end AffineEmbeddings
