import AffineEmbeddings.Space
import AffineEmbeddings.Mesh

/-! The maximum size of a thin translation packet. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

def sizes (n : ℕ) : Set ℕ := {t | ∃ P, m.Pool n P ∧ #P = t}

def capacity (n : ℕ) : ℝ := Real.log (sSup (m.sizes n) : ℕ)

variable [Fintype A]

lemma bounded_sizes (n : ℕ) : BddAbove (m.sizes n) := by
  refine ⟨(Fintype.card A+2)^(2*(m.spend+m.delay*n)+1),?_⟩
  rintro _ ⟨P,hP,rfl⟩
  exact hP.count

lemma Pool.le_cap {m : Model E F A} {n : ℕ} {P : Finset m.State} (hp : m.Pool n P)
    (hn : P.Nonempty) : Real.log (#P:ℝ) ≤ m.capacity n := by
  apply Real.log_le_log
  · exact_mod_cast card_pos.mpr hn
  exact Nat.cast_le.mpr (le_csSup (m.bounded_sizes n) ⟨P,hp,rfl⟩)

lemma cap_nonneg (s : m.State) (n : ℕ) : 0 ≤ m.capacity n := by
  simpa using (m.singleton_pool n s).le_cap (singleton_nonempty s)

lemma peak (s : m.State) (n : ℕ) :
    ∃ P, m.Pool n P ∧ P.Nonempty ∧ Real.log (#P:ℝ) = m.capacity n := by
  have hh : 1 ∈ m.sizes n := ⟨_,m.singleton_pool n s,card_singleton _⟩
  have h := m.bounded_sizes n
  obtain ⟨P,hp,he⟩ := Nat.sSup_mem ⟨_,hh⟩ h
  refine ⟨P,hp,card_pos.mp ?_,?_⟩
  · rw [he]
    exact le_csSup h hh
  rw [he,capacity]

lemma capacity_linear (s : m.State) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → m.capacity n ≤ C*n := by
  let x := Real.log ((Fintype.card A:ℝ)+2)
  have hx : 0 < x := Real.log_pos (by linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card A)])
  refine ⟨(2*((m.spend:ℝ)+m.delay)+1)*x,by positivity,?_⟩
  intro n hn
  obtain ⟨P,hP,hne,he⟩ := m.peak s n
  rw [← he]
  apply (Real.log_le_log (by exact_mod_cast card_pos.mpr hne : 0 < (#P:ℝ))
    (Nat.cast_le (α:=ℝ) |>.mpr hP.count)).trans
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  change (2*((m.spend:ℝ)+m.delay*n)+1)*x ≤ _
  rw [mul_right_comm _ x]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_right _ hx.le
  linarith only [hn',mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α:=ℝ) m.spend)]

end Model

end AffineEmbeddings
