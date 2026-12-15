import PricedCover.Moment

/-! Exact counting for one replicated coordinate, and independence across columns. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable [NeZero p] {Q : ℕ}

def column (p m Q n : ℕ) [NeZero p] :=
  (univ : Finset (Fin Q → Cyc p m)).filter fun x => ∀ j, dv p n ((x j).val:ℤ)

def fresh (p m Q n : ℕ) [NeZero p] :=
  (univ : Finset (Fin Q → Cyc p m)).filter fun x =>
    (∀ j, dv p n ((x j).val:ℤ)) ∧ (n < m → ∃ j, ¬dv p (n+1) ((x j).val:ℤ))

def colWeight (p m Q n : ℕ) :=
  (p^Q)^(m-n) - if n < m then (p^Q)^(m-(n+1)) else 0

lemma column_size (hp : p.Prime) {n : ℕ} (hn : n ≤ m) :
    (column p m Q n).card = (p^Q)^(m-n) := by
  let K := coord p m (fun _ : Fin Q => n)
  have c : (column p m Q n).card = Nat.card K := by
    have e : column p m Q n = (univ.filter fun x => x ∈ K) := by
      ext x
      simp only [column, K, mem_filter,mem_univ,true_and,coord_iff,tested n hn _ hp]
    rw [e, ←Fintype.card_coe, ←Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun x => by simp
  have h : size K * Nat.card K = Nat.card (Fin Q → Cyc p m) :=
    K.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup.symm
  have d : size K = p^(Q*n) := by
    simpa only [K,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      using coord_exact hp (fun _ : Fin Q => n) (fun _ => hn)
  rw [d, Nat.card_eq_fintype_card (α:=Fin Q → Cyc p m),Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  rw [c]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (Q*n))
  rw [h,←pow_mul,←pow_mul,←pow_add]
  congr 1; rw [←mul_add, Nat.add_sub_of_le hn, mul_comm]

lemma fresh_size (hp : p.Prime) {n : ℕ} (hn : n ≤ m) :
    (fresh p m Q n).card = colWeight p m Q n := by
  by_cases lt : n < m
  · have e : fresh p m Q n = column p m Q n \ column p m Q (n+1) := by
      ext x
      simp only [fresh,column,mem_sdiff,mem_filter,mem_univ,true_and,lt,
        not_forall,true_implies]
    have sub : column p m Q (n+1) ⊆ column p m Q n := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,fun j => ((mem_filter.mp hx).2 j).weaken (Nat.le_succ _)⟩
    rw [e,card_sdiff_of_subset sub,column_size hp hn,column_size hp lt, colWeight,if_pos lt]
  have e : fresh p m Q n = column p m Q n := by ext; simp [fresh,column,lt]
  rw [e,column_size hp hn,colWeight,if_neg lt,Nat.sub_zero]

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

lemma stratum_size (hp : p.Prime) (a : Labels m I V) :
    (stratum p m Q (numbers a)).card =
      ∏ i, ∏ v, colWeight p m Q (a i v).val := by
  let C := fun i v => fresh p m Q (a i v).val
  let e : ↥(stratum p m Q (numbers a)) ≃ (∀ i v, ↥(C i v)) :=
    { toFun := fun x i v => ⟨fun j => x.val i (v,j),
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.property).2 i v⟩⟩
      invFun := fun y => ⟨fun i u => (y i u.1).val u.2,
        mem_filter.mpr ⟨mem_univ _,fun i v => (mem_filter.mp (y i v).property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←Fintype.card_coe, ←Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_pi]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.card_pi]
  refine prod_congr rfl fun v _ => ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact fresh_size hp (Nat.le_of_lt_succ (a i v).isLt)

end
end PricedCover
