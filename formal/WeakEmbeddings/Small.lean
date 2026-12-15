import WeakEmbeddings.Charge

/-! Every small subfamily is billed at the same cap, with a linear surcharge on flagged pages. -/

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

variable {K L R P c t s j' : ℕ} {δ ε : ℝ}

open AdditiveGrowth
open scoped Pointwise
variable {h b C : ℝ} {S : Finset F} {I : Finset ℕ} {X : Set F}


namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {J U V : ℕ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def takings (l H n t K : ℕ) (δ : ℝ) (I : Finset ℕ) :=
  ∑ i ∈ I, Real.log #(e.offer a l H n i t δ K)

omit [FiniteDimensional ℝ E] in
lemma rent_nn (h₀ : 0 ≤ h) (hC : 0 ≤ C) (l H W V t K : ℕ) :
    0 ≤ e.rent a l H W V t K h C := by
  unfold rent
  have hallow := m.allowance_nn
  have := pulse_nonneg (¬e.Clear a l H W V t)
  positivity

lemma small (h₀ : 0 ≤ h) (hC : 0 ≤ C) (hp : m.Price b C)
    (hc : m.Capped (θ*m.α^l) (4*K) P h)
    (h' : m.Plan l K L R P δ ε) (hg : m.margin l ≤ 1)
    (ht : t+W ≤ T) (hr : l ≤ R) (hh : V+l ≤ H) (hw : V+P ≤ W)
    (hs : Model.Schedule n R t I) (ha : e.Current a l H W V n t I)
    (hI : #I ≤ L) :
    e.value l H W V K t a + b*e.takings a l H n t K δ I ≤ e.rent a l H W V t K h C := by
  by_cases he : I.Nonempty ∨ e.Clear a l H W V t
  · have hl : l ≤ t := by
      rcases he with ⟨i,hi⟩|he
      · have := (ha i hi).2.1.1.1
        have := hs.live _ hi
        omega
      exact he.1
    have ht' : t ≤ T := by omega
    have hb := e.state_band a hl ht'
    obtain ⟨j,hb₁,hb₂⟩ := e.realize a h' hI hg ht hr hh hw hs ha he
    have hx : e.exitSet a l H W V t j = m.Y ∨
        ∃ q : Sim F, e.exitSet a l H W V t j = q.act ⁻¹' m.Y := by
      rw [exitSet]
      split
      · exact Or.inl rfl
      exact Or.inr ⟨_,rfl⟩
    have hz := hp I (fun i => e.offer a l H n i t δ K) _ _ hx
      (e.canvas_ne a l H W V t K)
      (fun _ hi => e.offer_ne a (ha _ hi).2 t δ K)
      (e.canvas_sep a l H W V t K)
      (fun i hi => e.offer_sep a (ha _ hi).2 (by have := hs.live i hi;omega) ht' δ K)
      (hb₂.near hb h'.tail)
    exact hz.trans (e.charge a h₀ hc hb ((e.canvas_ne a _ _ _ _ _ _).add
      (e.sums_ne a (fun _ hi => (ha _ hi).2) _ _ _)) hb₁ hb₂)
  have he : I = ∅ ∧ ¬e.Clear a l H W V t := ⟨not_nonempty_iff_eq_empty.mp (not_or.mp he).1,(not_or.mp he).2⟩
  have hz : #(e.canvas a l H W V t K) = 1 := by
    apply card_eq_one.mpr
    refine ⟨e.pin l t a,?_⟩
    have hs : ∀ x ∈ e.canvas a l H W V t K, x = e.pin l t a := by
      intro x hx
      obtain ⟨c,hc,rfl⟩ := e.canvas_page a hx
      rw [(e.relates a hc).2.2 he.2]
    obtain ⟨x,hx⟩ := e.canvas_ne a l H W V t K
    ext y
    rw [mem_singleton]
    exact ⟨hs y,fun hy => by rw [hy,← hs x hx];exact hx⟩
  simp only [value,hz,takings,he.1,sum_empty,mul_zero,add_zero,Nat.cast_one,Real.log_one]
  exact e.rent_nn a h₀ hC l H W V t K

end Book
end World
end WeakEmbeddings
