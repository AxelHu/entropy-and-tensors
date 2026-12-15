import AffineEmbeddings.Basis

/-! An exact telescoping lower bound, with endpoint losses independent of the path length. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

lemma telescope (f : ℕ → ℝ) (t n : ℕ) :
    ∑ i ∈ range t, (f (i+n)-f i) = ∑ i ∈ range n, (f (t+i)-f i) := by
  have he := sum_range_add f t n
  rw [Nat.add_comm] at he
  have he' := sum_range_add f n t
  have heq : (∑ i ∈ range t, f (i+n)) = ∑ i ∈ range t, f (n+i) :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm]
  rw [sum_sub_distrib,sum_sub_distrib,heq]
  linarith only [he,he']

variable [Fintype A]

lemma small_time (m : Model E F A) (n : ℕ) :
    ∃ C : ℝ, ∀ (T : ℕ) (ω : Bits T) (P : Finset m.State), P.Nonempty → ∀ t < n,
      entropy P (m.history ω t) ≤ C := by
  refine ⟨Real.log (((Fintype.card A+2)^(2*(m.delay*n)+1):ℕ):ℝ),?_⟩
  intro T ω P hp t ht
  apply (entropy_bound hp (m.history ω t)).trans
  apply Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (hp.image _)))
  apply Nat.cast_le.mpr
  have h := State.emit_count P id (frag ω 0 t)
  rw [frag_length] at h
  exact h.trans (Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht.le)) le_rfl))

lemma last_time (m : Model E F A) (n : ℕ) :
    ∃ C : ℝ, ∀ T (ω : Bits T) (P : Finset m.State), m.Pool T P → P.Nonempty →
      ∀ t : ℕ, T ≤ n+t → Real.log #P - C ≤ entropy P (m.history ω t) := by
  obtain ⟨B,hB⟩ := m.count_uniform (m.unit n*m.b/2) (half_pos (mul_pos (m.unit_pos n) m.bp))
  refine ⟨Real.log B,?_⟩
  intro T ω P hp hn t ht
  apply entropy_lower hn
  intro x _
  apply hB _ (fun s => (atDay s ω t).anchor) (fun s _ => (atDay s ω t).anchor_mem)
  intro a ha b hb hab
  obtain ⟨ha,h₁⟩ := fibre_spec.mp ha
  obtain ⟨hb,h₂⟩ := fibre_spec.mp hb
  exact hp.distinct ha hb (h₁.trans h₂.symm) hab
    (by simpa only [frag_length] using ht)

lemma sweeping (m : Model E F A) (n W : ℕ) (hw : n+m.margin ≤ W) :
    ∃ C : ℝ, ∀ T U (ω : Bits T) (P : Finset m.State), m.Pool T P → P.Nonempty →
      T = W+U → n * Real.log #P - C ≤
      ∑ t ∈ range U, av P (fun s => Real.log #(basis P ω s t n)) := by
  obtain ⟨a,ha⟩ := small_time m n
  obtain ⟨b,hb⟩ := last_time m W
  refine ⟨n*(a+b),?_⟩
  intro T U ω P hp hn he
  calc
    _ = ∑ _ ∈ range n, (Real.log #P - b - a) := by rw [sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ range n, (entropy P (m.history ω (U+i))-entropy P (m.history ω i)) :=
      sum_le_sum fun i hi => sub_le_sub (hb _ ω _ hp hn (U+i) (by omega)) (ha _ ω _ hn i (mem_range.mp hi))
    _ = ∑ t ∈ range U, (entropy P (m.history ω (t+n))-entropy P (m.history ω t)) :=
      (telescope (fun i => entropy P (m.history ω i)) U n).symm
    _ ≤ _ := sum_le_sum fun t ht =>
      basis_fee hp ω hn (by have := mem_range.mp ht; omega)

end Model

end AffineEmbeddings
