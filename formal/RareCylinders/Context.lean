import RareCylinders.Digits

/-! Exact composition of the words from the example, without logarithmic clocks. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

noncomputable section
def compose (m : ℕ) (r : ℝ) (k : ℕ → ℕ) (x : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x
  | i+1 => runA m r (k i) (pulse m r (compose m r k x i))

theorem run_margin {m k l s t d : ℕ} (hm : 2 ≤ m) (hs : s+2 ≤ k)
    (hl : 2*m*k ≤ l) (hd : t+d+2 ≤ s) :
    m*(k+1+s)-1+2 ≤ l ∧
    m*(k+1+t)+1+m*d+2 ≤ m*(k+1+s)-1 := by
  have H := Nat.mul_le_mul_left m hs
  have G := Nat.mul_le_mul_left m hd
  constructor
  · have e : m*(k+1+s)+2 ≤ l := by linarith
    omega
  · have e : m*(k+1+t)+1+m*d+2+1 ≤ m*(k+1+s) := by linarith
    omega

theorem iterate_margin {m d : ℕ} {r : ℝ} (hm : 2 ≤ m)
    (hr : 0 < r) (hu : r ≤ 1/2) (k : ℕ → ℕ)
    {p z : ℝ × ℝ} (hp : square p) (hz : square z)
    {s t : ℕ} (hs : value m p ≤ r^s) (ht : r^t ≤ value m z)
    (ha : s+2 ≤ k 0) (hb : t+d+2 ≤ s)
    (q : ℕ) (jump : ∀ i < q, 2*m*k i ≤ k (i+1)) :
    ∃ s' t' : ℕ, square (compose m r k p q) ∧ square (compose m r k z q) ∧
      value m (compose m r k p q) ≤ r^s' ∧ r^t' ≤ value m (compose m r k z q) ∧
      s'+2 ≤ k q ∧ t'+m^q*d+2 ≤ s' := by
  induction q with
  | zero => exact ⟨s,t,hp,hz,hs,ht,ha,by simpa using hb⟩
  | succ q ih =>
    obtain ⟨S,T,Hp,Hz,Hs,Ht,Ha,Hb⟩ := ih (fun i hi => jump i (by omega))
    have hl := run_margin hm Ha (jump q (by omega)) Hb
    simp only [compose,pow_succ' m q,mul_assoc m (m^q) d]
    refine ⟨m*(k q+1+S)-1,m*(k q+1+T)+1,?_,?_,?_,?_,hl⟩
    · exact range_A (range_pulse Hp m hr hu) m (k q) hr (by linarith)
    · exact range_A (range_pulse Hz m hr hu) m (k q) hr (by linarith)
    · exact decrease hr hu hm Hp Hs (by omega)
    · exact increase hr hu Hz Ht
end

end RareCylinders
