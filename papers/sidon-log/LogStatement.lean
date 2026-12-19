import SidonLog

namespace SidonLog.IndependentLogStatement

/-- At all levels with at least one bit, every indexing prime in the
paper's congruence class has a unique representative, and it is odd. -/
theorem odd_compatible_residue {j p : ℕ} (hj : 1≤j) (hp : p%8=5) :
    ∃! a : Fin (2^j), 5^a.val ≡ p [MOD 2^(j+2)] ∧ a.val%2=1 := by
  have h₄ : p%4=1 := by omega
  obtain ⟨a,ha,hu⟩ := TwoAdic.exists_unique_log j p h₄
  exact ⟨a,⟨ha,TwoAdic.log_odd hj hp ha⟩,fun b hb => hu b hb.1⟩

theorem compatibility {j k p : ℕ} (hjk : j≤k)
    {a : Fin (2^k)} (ha : 5^a.val ≡ p [MOD 2^(k+2)]) :
    5^(a.val%2^j) ≡ p [MOD 2^(j+2)] :=
  TwoAdic.reduction hjk ha

#print axioms odd_compatible_residue
#print axioms compatibility

end SidonLog.IndependentLogStatement
