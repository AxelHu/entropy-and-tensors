import AffineEmbeddings.Transition
import AffineEmbeddings.WordCount

/-! Uniform length and scalar bounds on the target label. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

def delay : ℕ := (exists_pow_lt_of_lt_one m.ap m.Mlt).choose
lemma delay_spec : m.M^m.delay < m.α :=
  (exists_pow_lt_of_lt_one m.ap m.Mlt).choose_spec

lemma delayed (n : ℕ) : m.M^(m.delay*n) ≤ m.α^n := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg m.mp.le _) m.delay_spec.le _

variable {m} [Fintype A]

lemma State.emit_mem (s : m.State) {n : ℕ} {u : List Bool} (h : u.length ≤ n) :
    s.emit u ∈ short A (m.delay*n) := by
  rw [mem_short]
  exact (s.cut u).length m.up ((m.delayed n).trans
    ((m.pow_antitone h).trans (s.radius_bounds u).1))

lemma State.emit_count {Ω : Type*} (S : Finset Ω) (f : Ω → m.State)
    (u : List Bool) : #(S.image fun x => (f x).emit u) ≤
      (Fintype.card A+2)^(2*(m.delay*u.length)+1) := by
  apply le_trans _ (card_short _ _)
  apply card_le_card
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact (f x).emit_mem le_rfl

lemma State.rate_count {Ω : Type*} (S : Finset Ω) (f : Ω → m.State)
    (u : Ω → List Bool) {n : ℕ} (h : ∀ x ∈ S, (u x).length ≤ n) :
    #(S.image fun x => (word m.ψ ((f x).emit (u x))).r) ≤
      (m.delay*n+1)^Fintype.card A := by
  apply le_trans _ (card_rates m.ψ (m.delay*n))
  apply card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact mem_image_of_mem _ ((f x).emit_mem (h x hx))

end Model

end AffineEmbeddings
