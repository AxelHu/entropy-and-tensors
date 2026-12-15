import WeakEmbeddings.Closes

/-! Nonresonance implies separation outside a uniformly rare list of bad starts. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n : ℕ} {K : ℕ → Set (Emb E F)}

def Near (m : World E F A) (f g : Emb E F) (R : ℝ) : Prop :=
  ∀ x ∈ m.X, dist (ev f x) (ev g x) ≤ R

lemma Near.mono {f g : Emb E F} {r s : ℝ} (h : m.Near f g r) (hrs : r ≤ s) :
    m.Near f g s := fun x hx => (h x hx).trans hrs

lemma Near.symm {f g : Emb E F} {r : ℝ} (h : m.Near f g r) : m.Near g f r :=
  fun x hx => by rw [dist_comm]; exact h x hx

def closeTest (m : World E F A) (l : ℕ) (u u' : Bits n) (v v' : List A)
    (j : ℕ) : Set (Emb E F) :=
  {f | m.Near (m.through (List.ofFn u) v f) (m.through (List.ofFn u') v' f) (m.α^j) ∧
    ∀ x ∈ m.X, m.margin l*m.b*m.α^n ≤ dist (ev f ((word m.φ (List.ofFn u)).act x))
      (ev f ((word m.φ (List.ofFn u')).act x))}

lemma test_closes (m : World E F A) (l : ℕ) (u u' : Bits n) (v v' : List A) :
    Closes (m.closeTest l u u' v v')
      (agree m.X (word m.φ (List.ofFn u)) (word m.φ (List.ofFn u'))
        (word m.ψ v) (word m.ψ v')) := by
  constructor
  · intro j
    simp only [closeTest,Near,Set.setOf_forall,Set.setOf_and,through]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (((continuous_ev x).comp (continuous_push _ _)).dist
        ((continuous_ev x).comp (continuous_push _ _))) continuous_const)
      (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_ev _).dist (continuous_ev _)))
  · intro i j hij f hf
    exact ⟨Near.mono hf.1 (m.pow_antitone hij),hf.2⟩
  intro f hf x hx
  by_contra hn
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr hn) m.alt
  exact hj.not_ge ((hf j).1 x hx)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype A]

lemma test_rare (l : ℕ) (hnr : m.NoReturn) (hn : 0 < n) {u u' : Bits n} {v v' : List A}
    (hv : (word m.ψ v).r = (word m.ψ v').r) :
    m.Rare n (m.closeTest l u u' v v') := by
  apply escape u _ _ (m.test_closes l _ _ _ _)
  rintro S hs ⟨f,_,hf,_,hsplit⟩ a w
  have hp : 0 < (List.ofFn u ++ a).length := by simp; omega
  exact no_invariant_flat hs hv
    (fun _ hx => dist_pos.mp ((mul_pos (mul_pos (m.margin_pos l) m.bp) (m.apow n)).trans_le (hsplit _ hx))) (word m.φ a) m.src.cp m.src.ne
    (m.src.maps_word _) (m.src.maps_word _)
    (word_act_cat _ _ _) (word_r_cat _ _ _)
    (by rw [m.word_ratio];exact pow_lt_one₀ m.ap.le m.alt hp.ne')
    (by rw [m.word_ratio]; exact hnr _ hp w) hf

def bad (m : World E F A) (l n j : ℕ) : Set (Emb E F) :=
  {f | ∃ u u' : Bits n, ∃ v v' : List A, u ≠ u' ∧
      v.length ≤ m.delay*n ∧ v'.length ≤ m.delay*n ∧
      (word m.ψ v).r = (word m.ψ v').r ∧ f ∈ m.closeTest l u u' v v' j}

lemma bad_rare (l : ℕ) (hnr : m.NoReturn) (hn : 0 < n) : m.Rare n (m.bad l n) := by
  let I := ((univ : Finset (Bits n)) ×ˢ univ : Finset (Bits n × Bits n)).filter
    (fun p => p.1 ≠ p.2)
  let J := ((short A (m.delay*n)) ×ˢ short A (m.delay*n)).filter
    (fun p => (word m.ψ p.1).r = (word m.ψ p.2).r)
  let D (p : (Bits n × Bits n) × List A × List A) :=
    m.closeTest l p.1.1 p.1.2 p.2.1 p.2.2
  have h (p) (hp : p ∈ I ×ˢ J) : m.Rare n (D p) :=
    test_rare l hnr hn (mem_filter.mp (mem_product.mp hp).2).2
  apply (finite_rare _ _ h).mono
  rintro j f ⟨u,u',v,v',hu,hv,hv',he,hf⟩
  exact ⟨((u,u'),v,v'),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hu⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_short.mpr hv,mem_short.mpr hv'⟩,he⟩⟩,hf⟩

end World

end WeakEmbeddings
