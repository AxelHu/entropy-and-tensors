import FlagPacking.Compare

/-! Equality in the endpoint estimate forces integrality in every earlier layer. -/
namespace FlagPacking
open Finset
open Fintype (card)
variable {G : Type*} [Fintype G] {a b c r : ℕ} {p q : G → ℕ}

lemma rigidity {d w : ℕ} {f : G → ℕ} {F D : ℕ → ℕ} (ha : 0 < a) (hw : 0 < w)
    (step : ∀ i, D (i+1) = D i + F i)
    (vol : ∀ i ≤ r, d*F i ≤ w*count a f i)
    (cost : ∀ i ≤ r, a*(d*D i) ≤ w*depth a f i)
    (endpt : a*(d*D r) = w*depth a f r) :
    ∀ i < r, depth a f (i+1) = depth a f i + a*count a f i ∧ d*F i = w*count a f i := by
  induction r with
  | zero => intro i hi; omega
  | succ r ih =>
    rw [step, mul_add, mul_add] at endpt
    have t := Nat.mul_le_mul_left w (depth_step a r f)
    rw [mul_add,mul_left_comm w a] at t
    have u := cost r (by omega)
    have v := Nat.mul_le_mul_left a (vol r (by omega))
    have e : a*(d*D r) = w*depth a f r := by omega
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · refine ⟨Nat.eq_of_mul_eq_mul_left hw ?_,Nat.eq_of_mul_eq_mul_left ha (by omega)⟩
      rw [mul_add,mul_left_comm w a]
      omega
    · exact ih (fun j h => vol j (by omega)) (fun j h => cost j (by omega)) e i lt

lemma System.scaled_rigid {d w : ℕ} (s : System a b c p q) (hw : 0 < w)
    (v₀ : d*c ≤ w*count a p 0) (e : w*card G = d*(c*((b-1)+c).choose c)) :
    w*count a p 0 = d*c ∧ (∀ g, p g ≤ a*min b c → a ∣ p g) ∧
      (∀ h, q h ≤ a*min b c → a ∣ q h) := by
  obtain ⟨d₁,d₂⟩ := s.endpoints v₀ e
  have x := rigidity s.ha hw (A_succ b c) (fun i h => (s.dominates v₀ i h).m)
    (fun i h => (s.dominates v₀ i h).l) d₁
  have y := rigidity s.ha hw (B_succ b c) (fun i h => (s.dominates v₀ i h).n)
    (fun i h => (s.dominates v₀ i h).e) d₂
  have k := (x 0 (lt_min s.hb s.hc)).2
  rw [U_zero] at k
  exact ⟨k.symm,depth_integral s.ha (fun i h => (x i h).1),
    depth_integral s.ha (fun i h => (y i h).1)⟩

lemma System.rigid (s : System a b c p q)
    (e : card G = c*((b-1)+c).choose c) :
    count a p 0 = c ∧ (∀ g, p g ≤ a*min b c → a ∣ p g) ∧
      (∀ h, q h ≤ a*min b c → a ∣ q h) := by
  simpa only [one_mul] using s.scaled_rigid (d := 1) (Nat.zero_lt_one)
    (by simpa using s.initial) (by simpa using e)

lemma System.orbit_rigid (s : System a b c p q)
    (e : card G = count a p 0 * ((b-1)+c).choose c) :
    (∀ g, p g ≤ a*min b c → a ∣ p g) ∧ (∀ h, q h ≤ a*min b c → a ∣ q h) := by
  exact (s.scaled_rigid s.hc (le_of_eq (Nat.mul_comm (count a p 0) c))
    (by rw [e];ring)).2

end FlagPacking
