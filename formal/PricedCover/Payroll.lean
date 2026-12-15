import PricedCover.Sample

/-! Weighted aggregate costs. One unit of tag slack repairs the
integer cover by at most the largest slot weight. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}


variable [Fintype I] [DecidableEq I] [Fintype V] {Q M u : ℕ}
    {c : (I → V) → ℕ} {F : Family I} {w : I → ℕ}

omit [DecidableEq I] in
lemma raise_mass {a b : I → V → ℕ} (le : a ≤ b) (hw : ∀ i, w i ≤ M) :
    mass w b + M * cost a ≤ mass w a + M * cost b := by
  unfold mass cost
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h : ∑ v, a i v ≤ ∑ v, b i v := sum_le_sum fun v _ => le i v
  have l := hw i
  nlinarith

lemma repair_bound (valid : Valid F) (hw : ∀ i, w i ≤ M)
    (hu : ∀ a, Covers F c a → u ≤ mass w a)
    {a : I → V → ℕ} {b : (I → V) → ℕ} (h : Pays F c a b) :
    u ≤ mass w a + M * ∑ e, b e := by
  obtain ⟨a',ok,eq,le⟩ := augment_ge c valid a b h
  have h₀ := hu _ ok
  have d := raise_mass le hw
  rw [eq,mul_add] at d
  omega

theorem payroll (valid : Valid F) (hw : ∀ i, w i ≤ M)
    (hu : ∀ a, Covers F c a → u ≤ mass w a)
    {a : I → V × Fin Q → ℕ} {b : (I → V × Fin Q) → ℕ} (h : Pays F (blow Q c) a b) :
    Q^(Fintype.card I) * (Q*u) ≤
      Q^(Fintype.card I) * mass w a + Q * M * ∑ e, b e := by
  have bound (r : I → Fin Q) (_ : r ∈ univ) :
      u ≤ mass w (sample a r) + M * ∑ e, b (joinEdge r e) :=
    repair_bound valid hw hu (fun e => h (joinEdge r e))
  have d := Nat.mul_le_mul_left Q (sum_le_sum bound)
  rw [sum_add_distrib,←mul_sum,sample_deficit,sum_const,nsmul_eq_mul,Nat.cast_id,
    card_univ,Fintype.card_fun,Fintype.card_fin,mul_add,sample_mass,mul_left_comm,
    ←mul_assoc Q M] at d
  exact d

end
end PricedCover
