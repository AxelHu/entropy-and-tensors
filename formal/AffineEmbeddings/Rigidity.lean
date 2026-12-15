import AffineEmbeddings.Ledger

/-! Capacity cannot lose a fixed positive amount per scale on arbitrarily large experiments. -/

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

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}
variable {L W : ℕ} {ε : ℝ} {I : Finset ℕ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma cannot_drop (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) (c C : ℝ) (hc : 0 < c)
    (hd : ∃ k : ℕ, ∀ K ≥ k, ∃ n : ℕ, 0 < n ∧ ∃ u : ℕ, ∃ D : ℝ, ∀ M : ℕ,
      (↑(4*K):ℝ) * f (n*M+u) + c*K*(n*M+u:ℕ) ≤
        (↑(4*(n*M+u)):ℝ) * (f K+C) + D) : False := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨r,hr⟩ := exists_nat_gt (16*C/c)
  let i := k+r+1
  have hi : (0:ℝ) < i := by unfold i;positivity
  have hj : ∀ j : ℕ, ∀ K ≥ i, (j:ℝ)*(c/8)*K ≤ f K := by
    intro j
    induction j with
    | zero => intro K _; simpa using h K
    | succ j ih =>
      intro K hK
      have hk' : 0 < (K:ℝ) := hi.trans_le (Nat.cast_le.mpr hK)
      have hkc := ((div_lt_iff₀ hc).mp hr).le.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show r ≤ K by omega)) hc.le)
      obtain ⟨n,hn,u,D,hD⟩ := hk K (by omega)
      obtain ⟨N,hN⟩ := exists_nat_gt (4*D/(c*K))
      let M := N+i
      let T := n*M+u
      have ht := (Nat.le_mul_of_pos_left M hn).trans (Nat.le_add_right _ u)
      have ht' : (0:ℝ) < T := hi.trans_le (Nat.cast_le.mpr (by unfold T;omega))
      have htc := ((div_lt_iff₀ (mul_pos hc hk')).mp hN).le.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show N ≤ T by omega)) (mul_pos hc hk').le)
      have h₁ := ih T (by omega)
      have h₂ : (↑(4*K):ℝ) * f T + c*K*T ≤ (↑(4*T):ℝ) * (f K+C) + D := hD M
      push_cast at h₂ ⊢
      apply le_of_mul_le_mul_left _ ht'
      linarith only [mul_le_mul_of_nonneg_left h₁ hk'.le,
        mul_le_mul_of_nonneg_right hkc ht'.le,htc,h₂]
  obtain ⟨j,hj'⟩ := exists_nat_gt (f i / ((c/8)*i))
  exact ((div_lt_iff₀ (by positivity)).mp hj').not_ge (by rw [← mul_assoc]; exact hj j i le_rfl)

variable [Fintype A]

theorem rigidity (s : m.State) :
    ∃ n : ℕ, 0 < n ∧ ∃ v : List A, m.α^n = (word m.ψ v).r := by
  by_contra! h
  have hn : m.NoReturn := h
  obtain ⟨d,hd⟩ := m.has_test
  obtain ⟨b,hb,C,hp⟩ := pricing m
  exact cannot_drop (fun K => m.capacity (4*K)) (fun _ => m.cap_nonneg s _)
    (b*m.income d) C (mul_pos hb (m.income_pos d)) (hp.recur hb s hn hd)

end Model
end AffineEmbeddings
