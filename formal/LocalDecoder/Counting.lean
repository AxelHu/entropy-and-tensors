import LocalDecoder.Mesh

/-! Counting the endpoints of the test graph. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {n p : ℕ} [NeZero n]

omit [NeZero n] in
lemma balance (X Y : ℕ → Finset (Fin n))
    (cover : ∀ r < width n, ∀ i, i ∈ X r ∨ i ∈ Y (r+step i)) (i : Fin n) :
    width n ≤ ((range (width n)).filter (fun j => i ∈ X j)).card +
      ((range (2*width n)).filter (fun j => i ∈ Y j)).card := by
  let S := range (width n)
  let R := range (2*width n)
  have h : (S.filter (fun r => i ∉ X r)).card ≤ (R.filter (fun r => i ∈ Y r)).card := by
    refine card_le_card_of_injOn (fun j => j+step i) ?_ ?_
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have s : j < width n := mem_range.mp a
      exact mem_filter.mpr ⟨mem_range.mpr (by change j+step i < _;have := step_max i;omega), (cover _ s i).resolve_left b⟩
    · intro a _ b _ e; exact Nat.add_right_cancel e
  have z := Finset.card_filter_add_card_filter_not (s:=S) (fun j => i ∈ X j)
  rw [show S.card = width n from card_range _] at z
  exact z.ge.trans (Nat.add_le_add_left h _)

omit [NeZero n] in
lemma incidence (J : Finset ℕ) (X : ℕ → Finset (Fin n)) :
    (∑ i : Fin n, (J.filter fun r => i ∈ X r).card) = ∑ r ∈ J, (X r).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun r _ => by
    rw [←Finset.card_filter];simp

lemma wide (X Y : ℕ → Finset (Fin n))
    (cover : ∀ r < width n, ∀ i, i ∈ X r ∨ i ∈ Y (r+step i)) :
    (∃ r < width n, n ≤ 3*(X r).card) ∨ (∃ r < 2*width n, n ≤ 3*(Y r).card) := by
  have a := Finset.sum_le_sum (s:=univ) fun i _ => balance X Y cover i
  rw [Finset.sum_add_distrib,incidence,incidence,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
  by_contra! h
  have l : (∑ r ∈ range (width n), 3*(X r).card) ≤ width n*(n-1) := by
    refine (Finset.sum_le_sum (g:=fun _ => n-1) (fun j hj => ?_)).trans (by simp)
    have := h.1 j (mem_range.mp hj);change _ ≤ n-1;omega
  have r : (∑ j ∈ range (2*width n), 3*(Y j).card) ≤ 2*width n*(n-1) := by
    refine (Finset.sum_le_sum (g:=fun _ => n-1) (fun j hj => ?_)).trans (by simp)
    have := h.2 j (mem_range.mp hj);change _ ≤ n-1;omega
  rw [←Finset.mul_sum] at l r
  have b : width n*(n-1)<width n*n :=
    Nat.mul_lt_mul_of_pos_left (by have := NeZero.pos n;omega) (width_pos _)
  nlinarith

variable [NeZero p]

def Expensive (p n : ℕ) (C : Code (Fin n)) (K : Label p C) : Prop :=
  p^(unit n * n) ≤ (Nat.card (Input p C ⧸ K))^3

omit [NeZero n] [NeZero p] in
lemma costly (hp : p.Prime) {C : Code (Fin n)} (K : Label p C)
    (s : Stair C (unit n)) (h : n ≤ 3*(s.bill p K).card) : Expensive p n C K := by
  have c := Nat.pow_le_pow_left (s.bill_cost hp K) 3
  rw [←pow_mul] at c
  exact (Nat.pow_le_pow_right hp.pos
    (show unit n * n ≤ unit n * (s.bill p K).card * 3 by nlinarith [Nat.mul_le_mul_left (unit n) h])).trans c

theorem many_digits (hp : p.Prime)
    (K : ∀ r, Label p (right n r)) (L : ∀ r, Label p (left n r))
    (hK : ∀ r < width n, K r ≤ Code.U p (right n r))
    (hL : ∀ r < 2*width n, L r ≤ Code.U p (left n r))
    (route : ∀ r < width n, ∀ i : Fin n,
      Serves (probe p i r) (K r) (L (r+step i))) :
    (∃ r < width n, Expensive p n (right n r) (K r)) ∨
      (∃ r < 2*width n, Expensive p n (left n r) (L r)) := by
  let X := fun r => (ascending n r).bill p (K r)
  let Y := fun r => (descending n r).bill p (L r)
  have h (r : ℕ) (hr : r < width n) (i : Fin n) : i ∈ X r ∨ i ∈ Y (r+step i) :=
    obligation hp i r (hK _ hr) (hL _ (by have := step_max i;omega)) (route r hr i)
  rcases wide X Y h with ⟨r,hr,h⟩|⟨r,hr,h⟩
  · exact Or.inl ⟨r,hr,costly hp _ (ascending _ _) h⟩
  · exact Or.inr ⟨r,hr,costly hp _ (descending _ _) h⟩

end
end LocalDecoder
