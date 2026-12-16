import RareCylinders

/-!
Two finite results, stated using only Mathlib notation.
These are not statements of the full analytic probability estimates.
-/
namespace RareCylinderTests

/-- Either a smaller visible order saves precision, or the remaining
precision is already tiny before the displayed deadline. -/
theorem schedule {j : ℕ} {a T : ℝ} (hj : 0 < j) (ha : 0 < a) (hT : 0 < T)
    (R : ℕ → ℝ) (vis : ℕ → ℕ → Prop) (hr : R 0 = 1) (hmono : Antitone R)
    (hspeed : ∀ h t : ℕ, 0 < h → 2*h ≤ j → ¬vis h t → a * h ≤ T * (R t - R (t+1))) :
    (∃ h t : ℕ, 0 < h ∧ 2*h ≤ j ∧ (h:ℝ)^2 ≤ (j:ℝ)^2 * R t ∧ vis h t) ∨
    ∃ t : ℕ, (t:ℝ) ≤ 1+8*T/(a*j) ∧ (j:ℝ)^2 * R t < 4 :=
  RareCylinders.order_schedule hj ha hT R vis hr hmono hspeed

/-- On the entire image of the square by a run of l copies of A, the
next q blocks give a tiny value relative to the value from G(0,0).
The final number k q can be chosen freely above its lower bound.
It does not enter the actual q blocks (which use indices 0,...,q-1). -/
theorem cylinder {m l q d : ℕ} {r : ℝ} (hm : 2 ≤ m)
    (hr : 0 < r) (hu : r ≤ 1/2) (k : ℕ → ℕ) (hd : d+4 ≤ m*l)
    (hk : m*l+1 ≤ k 0) (jump : ∀ i < q, 2*m*k i ≤ k (i+1))
    {x : ℝ × ℝ} (hx : 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) :
    let F := fun z : ℝ × ℝ => z.1^m/(1+z.1^(2*m))+z.2
    let A := fun (i : ℕ) (z : ℝ × ℝ) => (r^i*z.1,r^(2*m*i)*z.2)
    let G := fun z : ℝ × ℝ => (r*F z,1/2+r*z.1)
    let W := fun z => Nat.rec (motive := fun _ => ℝ × ℝ) z
      (fun i u => A (k i) (G u)) q
    F (W (A l x)) ≤ r^(m^q*d+2)*F (W (0,1/2)) := by
  let f := fun (z : ℝ × ℝ) (q : ℕ) => Nat.rec (motive := fun _ => ℝ × ℝ) z
    (fun i u => RareCylinders.runA m r (k i) (RareCylinders.pulse m r u)) q
  have eq : ∀ (z : ℝ × ℝ) (n : ℕ), f z n = RareCylinders.compose m r k z n := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih =>
      change RareCylinders.runA m r (k n) (RareCylinders.pulse m r (f z n)) = _
      rw [ih,RareCylinders.compose]
  change RareCylinders.value m (f (RareCylinders.runA m r l x) q) ≤
    r^(m^q*d+2)*RareCylinders.value m (f (0,1/2) q)
  rw [eq,eq]
  exact RareCylinders.cylinder_ratio hm hr hu k hd hk jump hx

#print axioms schedule
#print axioms cylinder
end RareCylinderTests
