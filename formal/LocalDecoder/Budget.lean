import LocalDecoder.Counting

/-! Aggregate label size and a lower bound at every sufficiently large
input budget. All logarithms of indices are encoded by powers. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {n p : ℕ} [NeZero n]

variable [NeZero p]

theorem aggregate (hp : p.Prime)
    (K : ∀ r, Label p (right n r)) (L : ∀ r, Label p (left n r))
    (hK : ∀ r < width n, K r ≤ Code.U p (right n r))
    (hL : ∀ r < 2*width n, L r ≤ Code.U p (left n r))
    (route : ∀ r < width n, ∀ i : Fin n,
      Serves (probe p i r) (K r) (L (r+step i))) :
    p^(unit n * (width n * n)) ≤
      (∏ r ∈ range (width n), Nat.card (Input p (right n r) ⧸ K r)) *
      (∏ j ∈ range (2*width n), Nat.card (Input p (left n j) ⧸ L j)) := by
  let X := fun r => (ascending n r).bill p (K r)
  let Y := fun r => (descending n r).bill p (L r)
  have h (r : ℕ) (hr : r < width n) (i : Fin n) : i ∈ X r ∨ i ∈ Y (r+step i) :=
    obligation hp i r (hK _ hr) (hL _ (by have := step_max i;omega)) (route r hr i)
  have a := Finset.sum_le_sum (s:=univ) fun i _ => balance X Y h i
  rw [Finset.sum_add_distrib,incidence,incidence,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_comm n] at a
  apply le_trans (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left (unit n) a))
  rw [Nat.mul_add,pow_add,Finset.mul_sum,Finset.mul_sum,←Finset.prod_pow_eq_pow_sum,
    ←Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (prod_le_prod (by intros;omega) fun i _ => (ascending n i).bill_cost hp _)
    (prod_le_prod (by intros;omega) fun i _ => (descending n i).bill_cost hp _)

omit [NeZero n] in
lemma unit_val (n : ℕ) : unit n = 16^n := by
  unfold unit width
  rw [←mul_pow];rfl

omit [NeZero n] in
lemma scale {b : ℕ} (hb : 96 ≤ b) :
    ∃ n : ℕ, 0 < n ∧ 6*unit n ≤ b ∧ b*Nat.log 16 b ≤ unit n*n*192 := by
  let n := Nat.log 16 (b/6)
  have hn : 1 ≤ n := Nat.le_log_of_pow_le (by decide) (by simp;omega)
  have bl : unit n ≤ b/6 := by
    rw [unit_val];exact Nat.pow_log_le_self _ (by omega)
  have bu : b/6 < 16^n.succ := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ,←unit_val] at bu
  have q : Nat.log 16 b < n+2 := Nat.log_lt_of_lt_pow (by omega) (by
    rw [pow_add,←unit_val];norm_num;omega)
  refine ⟨n,hn,by omega,?_⟩
  exact (Nat.mul_le_mul (show b ≤ 96*unit n by omega)
    (show Nat.log 16 b ≤ 2*n by omega)).trans_eq (by ring)

def High (p b : ℕ) (C : Code (Fin n)) (K : Label p C) : Prop :=
  p^(b * Nat.log 16 b) ≤ (Nat.card (Input p C ⧸ K))^(3*192)

omit [NeZero n] [NeZero p] in
lemma convert_cost (hp : p.Prime) {b : ℕ} (hs : b*Nat.log 16 b ≤ unit n*n*192)
    {C : Code (Fin n)} {K : Label p C} (h : Expensive p n C K) :
    High p b C K := by
  have e := Nat.pow_le_pow_left h 192
  rw [←pow_mul,←pow_mul] at e
  exact (Nat.pow_le_pow_right hp.pos hs).trans e

omit [NeZero n] in
theorem lower (hp : p.Prime) {b : ℕ} (hb : 96 ≤ b) :
    ∃ n : ℕ, ∃ _ : NeZero n, (∀ r < 2*width n, size n r ≤ b) ∧
    ∀ (K : ∀ r, Label p (right n r)) (L : ∀ r, Label p (left n r)),
    (∀ r < width n, K r ≤ Code.U p (right n r)) →
    (∀ r < 2*width n, L r ≤ Code.U p (left n r)) →
    (∀ r < width n, ∀ i : Fin n,
      Serves (probe p i r) (K r) (L (r+step i))) →
    (∃ r < width n, High p b (right n r) (K r)) ∨
      (∃ r < 2*width n, High p b (left n r) (L r)) := by
  obtain ⟨n,hn,hu,hs⟩ := scale hb
  haveI : NeZero n := ⟨hn.ne'⟩
  refine ⟨n,inferInstance,fun _ h => (size_max h).trans hu,?_⟩
  intro K L hK hL hr
  rcases many_digits hp K L hK hL hr with ⟨r,h,h'⟩|⟨r,h,h'⟩
  · exact Or.inl ⟨r,h,convert_cost hp hs h'⟩
  · exact Or.inr ⟨r,h,convert_cost hp hs h'⟩

#print axioms admissible
#print axioms lower
#print axioms aggregate

end
end LocalDecoder
