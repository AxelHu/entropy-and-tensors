import PricedCover.Replicas
import PricedCover.Conversion

/-! Selecting one replica in each slot independently. Summing the
deficit over all selections charges each lifted edge just once. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V] {Q : ℕ}

lemma sample_slot (i : I) (f : Fin Q → ℕ) :
    Q * (∑ r : I → Fin Q, f (r i)) = Q^(Fintype.card I) * ∑ s, f s := by
  let A := (I → Fin Q) × Fin Q
  let h : A → A := fun rs => (update rs.1 i rs.2, rs.1 i)
  have hi : Involutive h := by
    intro rs
    simp [h]
  have e := Fintype.sum_equiv hi.toPerm
    (fun rs => f (rs.1 i)) (fun rs => f rs.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa only [sum_const,card_univ,Fintype.card_fin,Fintype.card_fun,
    nsmul_eq_mul,Nat.cast_id,←mul_sum] using e

def sample (a : I → V × Fin Q → ℕ) (r : I → Fin Q) : I → V → ℕ :=
  fun i v => a i (v,r i)

lemma sample_mass (a : I → V × Fin Q → ℕ) (w : I → ℕ) :
    Q * (∑ r, mass w (sample a r)) = Q^(Fintype.card I) * mass w a := by
  unfold mass sample
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [←mul_sum]
  rw [mul_left_comm Q,mul_left_comm (Q^_),Fintype.sum_prod_type,sum_comm]
  congr 1
  rw [mul_sum,mul_sum]
  exact sum_congr rfl (fun v _ => sample_slot i (fun s => a i (v,s)))

def joinEdge (r : I → Fin Q) (e : I → V) := fun i => (e i,r i)

lemma sample_deficit (b : (I → V × Fin Q) → ℕ) :
    (∑ r, ∑ e, b (joinEdge r e)) = ∑ e, b e := by
  let E : ((I → Fin Q) × (I → V)) ≃ (I → V × Fin Q) :=
    { toFun := fun re => joinEdge re.1 re.2
      invFun := fun d => (fun i => (d i).2,fun i => (d i).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←Fintype.sum_prod_type' (f:=fun r e => b (joinEdge r e))]
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

end
end PricedCover
