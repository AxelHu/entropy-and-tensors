import PricedCover.Precision

/-! Counting the possible silent contractions in the replicated form. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable [NeZero p] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma coord_exact (hp : p.Prime) (a : V → ℕ) (ha : ∀ v, a v ≤ m) :
    size (coord p m a) = p^(∑ v, a v) := by
  refine le_antisymm (coord_cost hp a) (le_trans ?_ (price_cost _ hp))
  apply Nat.pow_le_pow_right hp.pos
  apply sum_le_sum
  intro v _
  obtain ⟨x,hx,nz,_⟩ := hasRow (coord p m a) hp v
  have h := (coord_iff a _).mp hx v
  rw [Pi.smul_apply,reduce_eq,←mul_smul,←pow_add,nsmul_eq_mul,Nat.cast_pow,
    ←Int.cast_natCast,←Int.cast_pow,←Int.cast_mul,dv.cast] at h
  by_contra! lt
  have := ha v
  exact nz (h.drop hp (by omega))

variable [Fintype I] [DecidableEq I]

lemma block_card (K : I → Obs p m V) :
    (block K).card * (∏ i, size (K i)) = Fintype.card (Data p m I V) := by
  let e : ↥(block K) ≃ (∀ i, K i) :=
    { toFun := fun x i => ⟨x.val i,(mem_filter.mp x.property).2 i⟩
      invFun := fun y => ⟨fun i => y i,mem_filter.mpr ⟨mem_univ _,fun i => (y i).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : (block K).card = Nat.card (∀ i, K i) := by
    rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [h,Nat.card_pi,mul_comm,←prod_mul_distrib,←Nat.card_eq_fintype_card]
  unfold Data
  rw [Nat.card_pi]
  exact prod_congr rfl fun i _ =>
    (K i).toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup.symm

lemma tile_card (hp : p.Prime) (a : I → V → ℕ) (ha : ∀ i v, a i v ≤ m) (Q : ℕ) :
    (tiles p m Q a).card * p^(Q * cost a) =
      Fintype.card (Data p m I (V × Fin Q)) := by
  have h := block_card (fun i => coord p m (fun u : V × Fin Q => a i u.1))
  have key (i : I) : size (coord p m (fun u : V × Fin Q => a i u.1)) =
      p^(∑ u : V × Fin Q, a i u.1) :=
    coord_exact hp _ (fun u => ha i u.1)
  simp only [key,Fintype.sum_prod_type,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    prod_pow_eq_pow_sum,←mul_sum] at h
  simpa only [cost, tiles] using h

abbrev Labels (m : ℕ) (I V : Type) := I → V → Fin (m+1)
def numbers (a : Labels m I V) : I → V → ℕ := fun i v => (a i v).val

theorem silence_bound (hp : p.Prime) (c : (I → V) → ℕ)
    (hc : ∀ e, c e ≤ m) (r : ℕ) (hr : ∀ a, AddCover c a → r ≤ cost a) (Q : ℕ) :
    (silence p m (blow Q c)).card * p^(Q*r) ≤
      Fintype.card (Labels m I V) * Fintype.card (Data p m I (V × Fin Q)) := by
  let S := univ.filter fun a : Labels m I V => AddCover c (numbers a)
  let A := fun a : Labels m I V => tiles p m Q (numbers a)
  have inc : silence p m (blow Q c) ⊆ S.biUnion A := by
    intro x h
    obtain ⟨a,ha,hx⟩ := tile_cover hp c hc x h
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,hx⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card inc).trans card_biUnion_le))
  rw [sum_mul]
  have hit : ∀ a ∈ S, (A a).card * p^(Q*r) ≤
        Fintype.card (Data p m I (V × Fin Q)) := by
    intro a ha
    rw [←tile_card hp (numbers a) (fun i v => Nat.le_of_lt_succ (a i v).isLt) Q]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos
      (Nat.mul_le_mul_left Q (hr _ (mem_filter.mp ha).2)))
  have q := sum_le_sum hit
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at q
  exact q.trans (Nat.mul_le_mul_right _ (card_le_univ _))

end
end PricedCover
