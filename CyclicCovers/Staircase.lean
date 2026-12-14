import CyclicCovers.Costs
import Mathlib.Order.Interval.Finset.Fin

/-! A concrete family of finite uniform multipartite hypergraphs;
each part has the same positive heights L,...,1 followed by zeroes. -/
namespace CyclicCovers
open Finset

variable {d n L N : ℕ}

def height (L : ℕ) (_ : Fin d) (v : Fin n) : ℕ := L - v.val
def base (L N : ℕ) (e : Fin d → Fin n) : Prop :=
  N ≤ ∑ i, height L i (e i)
def graph (L N : ℕ) (e : Fin d → Fin n × ZMod N) : Prop :=
  lift N (base L N) (height L) e

lemma half_sum (L : ℕ) : 2 * ∑ j ∈ range L, (L-j) = L * (L+1) := by
  rw [← sum_range_reflect]
  have h : ∑ j ∈ range L, (L-(L-1-j)) = ∑ j ∈ range L, (j+1) :=
    sum_congr rfl fun j hj => by have := mem_range.mp hj; omega
  rw [h,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  clear h
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    nlinarith

theorem height_sum (d : ℕ) (hn : L ≤ n) :
    2 * ∑ i : Fin d, ∑ v : Fin n, height L i v = d * L * (L+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : ∑ v : Fin (L+k), (L-v.val) = ∑ j ∈ range L, (L-j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => L-j),sum_range_add]
    have h : ∑ j ∈ range k, (L-(L+j)) = 0 := sum_eq_zero fun _ _ => by omega
    rw [h,add_zero]
  simp only [height,e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [mul_left_comm,half_sum,mul_assoc]

lemma missing (s : Finset (Fin n)) (h : s.card < n) :
    ∃ v : Fin n, v ∉ s ∧ v.val ≤ s.card := by
  let b := (⟨s.card,h⟩ : Fin n)
  have h' : s.card < (Iic b).card := by rw [Fin.card_Iic]; exact Nat.lt_succ_self _
  obtain ⟨v,hv,hw⟩ := exists_mem_notMem_of_card_lt_card h'
  exact ⟨v,hw,(show v ≤ b from mem_Iic.mp hv)⟩

lemma part_cost (s : Fin d → Finset (Fin n)) (i : Fin d) :
    (s i).card ≤ cost s := single_le_sum (f := fun i => (s i).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem base_cost (hn : d*L < n) {s : Fin d → Finset (Fin n)}
    (h : Hits (base L N) s) : d*L + 1 ≤ cost s + N := by
  by_contra! hc
  have hl : cost s < n := by omega
  choose e he hb using fun i => missing (s i) ((part_cost s i).trans_lt hl)
  have he' : base L N e := by
    have hle : ∑ _ : Fin d, L ≤ ∑ i, (height L i (e i) + (s i).card) := by
      apply sum_le_sum
      intro i _
      have := hb i
      unfold height
      omega
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hle
    unfold base
    unfold cost at hc
    omega
  obtain ⟨i,hi⟩ := h _ he'
  exact he i hi

theorem lifted_cost [NeZero N] (hn : d*L < n) {C : Fin d → Finset (Fin n × ZMod N)}
    (hi : Invariant C) (hc : Hits (graph L N) C) :
    (d*L + 1)*N ≤ cost C + N*N := by
  obtain ⟨D,hd,rfl⟩ := reduce (H := base L N) (w := height L) (fun _ he => he) hi hc
  rw [cost_full,← add_mul]
  exact Nat.mul_le_mul_right _ (base_cost hn hd)

theorem example_family (d n L N : ℕ) [NeZero N] (hn : d*L < n)
    (hL : L ≤ N) (hln : L ≤ n) :
    Closed (graph L N (d := d) (n := n)) ∧
    (∃ C, Hits (graph L N (d := d) (n := n)) C ∧ 2*cost C = d*L*(L+1)) ∧
    ∀ C, Invariant C → Hits (graph L N (d := d) (n := n)) C →
      (d*L+1)*N ≤ cost C + N*N := by
  refine ⟨closed N _ _,⟨segments N (height L),hit_segments N _ _,?_⟩,
    fun _ h k => lifted_cost hn h k⟩
  rw [cost_segments (w := height L (n := n) (d := d)) (fun _ v => (Nat.sub_le L v.val).trans hL)]
  exact height_sum d hln

end CyclicCovers
