import ReplicaBounds.Rank

/-!
The two-dimensional singlet straightening and its strictly
decreasing crossing potential, usable one node at a time.
-/
namespace ReplicaBounds.Pairing

def edge (x y : Bit) : ℤ := if x = y then 0 else if x=0 then 1 else -1

theorem smooth : ∀ a b c d : Bit,
    edge a c * edge b d = edge a b * edge c d + edge a d * edge b c := by decide

def cross (x y : Bool) : ℕ := if x = y then 0 else 1

theorem monotone : ∀ a b c d : Bool, (a=c → b=d → a=b) →
    cross a b + cross c d ≤ cross a c + cross b d ∧
    cross a d + cross b c ≤ cross a c + cross b d := by decide

theorem descend {I T : Type*} [AddCommGroup T] (μ : I → ℕ)
    (planar : I → Prop) (value : I → T)
    (step : ∀ i, ¬planar i → ∃ j k, μ j < μ i ∧ μ k < μ i ∧ value i = value j+value k)
    (i : I) (nonzero : value i ≠ 0) : ∃ j, planar j ∧ value j ≠ 0 ∧ μ j ≤ μ i := by
  classical
  let P (n : ℕ) := ∃ j, value j ≠ 0 ∧ μ j = n
  have yes : ∃ n, P n := ⟨_,i,nonzero,rfl⟩
  obtain ⟨j,p,e⟩ := Nat.find_spec yes
  refine ⟨j,?_,p,e.trans_le (Nat.find_min' yes ⟨i,nonzero,rfl⟩)⟩
  by_contra bad
  obtain ⟨u,v,hu,hv,q⟩ := step j bad
  have vanish (x) (hx : μ x < μ j) : value x = 0 := by
    by_contra h
    have g := Nat.find_min' yes (m := μ x) ⟨x,h,rfl⟩
    omega
  exact p (by rw [q,vanish u hu,vanish v hv,add_zero])

end ReplicaBounds.Pairing
