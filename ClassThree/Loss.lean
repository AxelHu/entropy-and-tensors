import ClassThree.Equality

/-! # Maximal loss in passing to a quotient -/
namespace ClassThree
open Subgroup
variable {G : Type*} [Group G] {A B C D N : Subgroup G}
variable [Finite G] [N.Normal]

lemma wt_sup (A N : Subgroup G) [N.Normal] :
    wt (A ⊔ N) + wt (A ⊓ N) = wt A + wt N := by
  unfold wt
  rw [← Real.log_mul (pos _).ne' (pos _).ne',
      ← Real.log_mul (pos _).ne' (pos _).ne',
      ← Nat.cast_mul, ← Nat.cast_mul, inter_card]

lemma wt_zero (H : Subgroup G) : 0 ≤ wt H :=
  Real.log_nonneg (by exact_mod_cast (Nat.card_pos : 0 < Nat.card H))

lemma firstLoss (A B C D N : Subgroup G) [N.Normal] :
    score A B C D - wt N ≤ score (A ⊔ N) B C D := by
  have e : A ≤ A ⊔ N := le_sup_left
  have l := gain B (inf_le_inf_right C e)
  have m := gain B (inf_le_inf_right D e)
  rw [inf_right_comm A C B,inf_right_comm (A ⊔ N) C B] at l
  rw [inf_right_comm A D B,inf_right_comm (A ⊔ N) D B] at m
  unfold score
  linarith only [l,m,wt_sup A N,wt_zero (A ⊓ N),wt_le (inf_le_inf_right B e)]

def MaxLoss (A B C D N : Subgroup G) : Prop :=
  score (A ⊔ N) (B ⊔ N) (C ⊔ N) (D ⊔ N) ≤ score A B C D - wt N

omit [Finite G] [N.Normal] in
lemma MaxLoss.left (h : MaxLoss A B C D N) : MaxLoss B A C D N := by
  unfold MaxLoss; rw [swap₁,swap₁ A B]; exact h

omit [Finite G] [N.Normal] in
lemma MaxLoss.right (h : MaxLoss A B C D N) : MaxLoss A B D C N := by
  unfold MaxLoss; rw [swap₂,swap₂ A B C D]; exact h

lemma MaxLoss.initial (h : MaxLoss A B C D N) :
    score (A ⊔ N) B C D ≤ score A B C D - wt N :=
  ((growB B C D le_sup_right).trans ((growC C D le_sup_right le_sup_right).trans
    (growD _ _ le_sup_right le_sup_right))).trans h

lemma MaxLoss.one (h : MaxLoss A B C D N) :
    A ⊓ N = ⊥ ∧ (A ⊔ N) ⊓ B = A ⊓ B ∧ (A ⊔ N) ⊓ C = A ⊓ C := by
  have e : A ≤ A ⊔ N := le_sup_left
  have l := gain B (inf_le_inf_right C e)
  have m := gain B (inf_le_inf_right D e)
  rw [inf_right_comm A C B,inf_right_comm (A ⊔ N) C B] at l
  rw [inf_right_comm A D B,inf_right_comm (A ⊔ N) D B] at m
  have v := h.initial
  unfold score at v
  have ne := wt_zero (A ⊓ N)
  have st := wt_sup A N
  have p := wt_le (inf_le_inf_right B e)
  have t := gain C (inf_le_inf_right B e)
  refine ⟨(wt_eq bot_le ?_).symm,(wt_eq (inf_le_inf_right B e) ?_).symm,
    (wt_eq (inf_le_inf_right C e) ?_).symm⟩
  · linarith only [l,m,v,p,st,wt_zero (⊥ : Subgroup G)]
  · linarith only [l,m,v,ne,st]
  · linarith only [m,v,ne,st,t]

omit [Finite G] in
lemma reflectMeet (e : (A ⊔ N) ⊓ B = A ⊓ B) (a : A ⊓ N = ⊥) :
    (B ⊔ N) ⊓ A ≤ B := by
  intro t ht
  obtain ⟨b,hb,n,hn,u⟩ := mem_sup_of_normal_right.mp ht.1
  have r : b ∈ (A ⊔ N) ⊓ B := by
    refine ⟨?_,hb⟩
    have x := (A ⊔ N : Subgroup G).div_mem ((le_sup_left : A ≤ A ⊔ N) ht.2)
      ((le_sup_right : N ≤ A ⊔ N) hn)
    simpa [←u] using x
  rw [e] at r
  have k : n ∈ A ⊓ N := ⟨by
    simpa [←u] using A.mul_mem (A.inv_mem r.1) ht.2,hn⟩
  rw [a,mem_bot] at k
  rwa [← u,k,mul_one]

lemma MaxLoss.last (h : MaxLoss A B C D N) : wt N ≤ wt ((C ⊔ N) ⊓ D) - wt (C ⊓ D) := by
  have c : C ⊓ N = ⊥ := by
    apply le_bot_iff.mp
    rw [←h.one.1]
    refine le_inf ?_ inf_le_right
    have e : C ⊓ N ≤ (A ⊔ N) ⊓ C := le_inf (inf_le_right.trans le_sup_right) inf_le_left
    rw [h.one.2.2] at e
    exact e.trans inf_le_left
  have e : C ≤ C ⊔ N := le_sup_left
  have a : N ≤ A ⊔ N := le_sup_right
  have b : N ≤ B ⊔ N := le_sup_right
  have l := gain ((A ⊔ N) ⊓ (B ⊔ N)) e
  rw [inf_comm C,inf_comm (C ⊔ N)] at l
  have m := fullGain C a
  rw [inf_comm (C ⊔ N),inf_comm C] at m
  have n := fullGain C b
  rw [inf_comm (C ⊔ N),inf_comm C] at n
  have f := (growD (C ⊔ N) D a b).trans
    ((show _ ≤ _ from h).trans ((firstLoss A B C D N).trans (growB _ _ _ a)))
  have g := wt_sup C N
  rw [c,show wt (⊥ : Subgroup G) = 0 by simp [wt]] at g
  unfold score at f
  linarith only [f,l,m,n,g]

end ClassThree
