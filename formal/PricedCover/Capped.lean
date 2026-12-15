import PricedCover.Sharp

/-! A deadline count with demands clipped at the ring exponent. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {m : ℕ} {I V : Type}

variable {J : Type} [Fintype J]

lemma charge_task (a d m : ℕ) (hd : d ≤ 1) :
    m * d ≤ (∑ t ∈ range m, if a ≤ t then d else 0) + a := by
  have eq : ∑ t ∈ range m, (if a ≤ t then 0 else d) =
      min a m * d := by
    have e : (range m).filter (fun t => t < a) = range (min a m) := by
      ext t
      simp [and_comm]
    have u (t : ℕ) : (if a ≤ t then 0 else d) = (if t < a then d else 0) := by
      split_ifs <;> omega
    simp_rw [u]
    rw [←sum_filter,e,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have b : m * d = (∑ t ∈ range m, if a ≤ t then d else 0) +
      (∑ t ∈ range m, if a ≤ t then 0 else d) := by
    rw [←sum_add_distrib]
    have v (t : ℕ) : (if a ≤ t then d else 0) + (if a ≤ t then 0 else d) = d := by
      split <;> simp
    simp [v]
  rw [eq] at b
  rw [b]
  exact Nat.add_le_add_left ((Nat.mul_le_mul (min_le_left _ _) hd).trans_eq (mul_one a)) _

lemma cutoff_count (d a : J → ℕ) (one : ∀ j, d j ≤ 1)
    (h : ∀ t < m, workload d a t ≤ t) :
    2*m*(∑ j, d j) ≤ 2 * (∑ j, a j) + m*(m-1) := by
  have u := sum_le_sum (s:=univ) (fun j _ => charge_task (a j) (d j) m (one j))
  rw [←mul_sum,sum_add_distrib,sum_comm] at u
  have v : ∑ t ∈ range m, workload d a t ≤ ∑ t ∈ range m, t :=
    sum_le_sum fun t ht => h _ (mem_range.mp ht)
  unfold workload at v
  rw [←sum_range_id_mul_two]
  rw [mul_assoc]
  omega

variable [Fintype I] [Fintype V]

def clipped (m : ℕ) (d : I → V → ℕ) (e : I → V) :=
  min m (demand d e)

lemma cap_deadline (d a : I → V → ℕ) (one : ∀ i v, d i v ≤ 1)
    (z : Reserves a) (h : PowerCover (clipped m d) a) :
    2*m*cost d ≤ 2*cost a + m*(m-1) := by
  classical
  suffices u : 2*m*(∑ j, flat d j) ≤ 2*(∑ j, flat a j) + m*(m-1) by
    simpa only [cost,Fintype.sum_prod_type,flat] using u
  apply cutoff_count (flat d) (flat a) (fun j => one j.1 j.2)
  intro t ht
  have take (i : I) : ∃ v, a i v ≤ t ∧ workload (d i) (a i) t ≤ height d i v := by
    apply workload_attained (d i) _ (priority i) t
    obtain ⟨v,hv⟩ := z i
    exact ⟨v,by simp [hv]⟩
  choose e he hh using take
  obtain ⟨i,hi⟩ := h e
  have l : min m (demand d e) ≤ t := hi.trans (he i)
  apply le_trans _ (show demand d e ≤ t by omega)
  unfold workload
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun i _ => hh i)

lemma unit_clip (d a : I → V → ℕ) (one : ∀ i v, d i v ≤ 1)
    (big : m * cost d ≤ Fintype.card V) (h : PowerCover (clipped m d) a) :
    2*m*cost d ≤ 2*cost a + m*(m-1) := by
  by_cases z : cost a < Fintype.card V
  · exact cap_deadline d a one (reserves_of_cost z) h
  rw [mul_assoc]
  omega

end
end PricedCover
