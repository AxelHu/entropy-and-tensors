import ClassThree.Main
import ClassThree.Reverse

/-! # Rigidity of every equality diagram in class at most three -/
namespace ClassThree
open Subgroup QuotientGroup
universe u
variable {G : Type u} [Group G] {A B C D N : Subgroup G} [Finite G]

lemma Fill.saturated [N.Normal] (h : N ≤ A ∨ N ≤ B ∨ N ≤ C ∨ N ≤ D)
    (v : score (A ⊔ N) (B ⊔ N) (C ⊔ N) (D ⊔ N) ≤ score A B C D)
    (k : Fill (A ⊔ N) (B ⊔ N) (C ⊔ N) (D ⊔ N)) : Fill A B C D := by
  have a : N ≤ A ⊔ N := le_sup_right
  have b : N ≤ B ⊔ N := le_sup_right
  have z := (k.right.backC a b).right.backC a b
  have t := ((growC C D a b).trans (growD _ _ a b)).trans v
  rcases h with h|h|h|h
  · rw [sup_eq_left.mpr h] at t z
    rw [← swap₁,←swap₁ A B] at t
    exact (z.left.backAB h t).left
  · rw [sup_eq_left.mpr h] at t z
    exact z.backAB h t
  · have g := (growB B C D a).trans t
    have l := t.trans (growAC A B D h)
    rw [←swap₁,←swap₁ (A ⊔ N) B] at l
    exact (z.left.backAB a l).left.backAC h g
  · have g := (growB B C D a).trans t
    rw [←swap₂,←swap₂ A B] at g
    have l : score (A ⊔ N) (B ⊔ N) C D ≤ score (A ⊔ N) B C D := t.trans (by
      rw [←swap₂,←swap₂ (A ⊔ N) B]
      exact growAC A B C h)
    rw [←swap₁,←swap₁ (A ⊔ N) B] at l
    exact ((z.left.backAB a l).left.right.backAC h g).right

def Rigid (G : Type u) [Group G] := ∀ A B C D : Subgroup G, 0 ≤ score A B C D → Fill A B C D

theorem rigid_by_order (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G] [Low G],
    Nat.card G = n → Rigid G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G gr fin lowG e A B C D ge
    by_contra bad
    have tight : Tight A B C D := by
      constructor
      intro M hp
      by_contra hn
      have hm : Nat.card M < Nat.card G := lt_of_not_ge (fun h => hn (eq_top_of_le_card M h))
      haveI := subLow M
      have hh := (ing_iff _ _ _ _).mp (by_order _ M rfl
        (A.subgroupOf M) (B.subgroupOf M) (C.subgroupOf M) (D.subgroupOf M))
      rw [sub_score] at hh
      have x := wt_eq (show C ⊓ D ⊓ M ≤ C ⊓ D from inf_le_left) (by linarith only [ge,hp,hh])
      apply bad
      apply Fill.restrict M (show C ⊓ D ≤ M by rw [← x]; exact inf_le_right)
      apply ih _ (hm.trans_eq e) M rfl
      rw [sub_score]
      rw [x] at hp
      linarith only [ge,hp]
    have aux (H : Subgroup G) (s : H = A ∨ H = B ∨ H = C ∨ H = D) : Clear H := by
      let N := H ⊓ center G
      haveI : N.Normal := ⟨fun x hx y => by
        rw [mem_center_iff.mp hx.2 y, mul_inv_cancel_right]; exact hx⟩
      intro a ha hc
      by_contra hn
      haveI : Nontrivial N := ⟨⟨a,ha,hc⟩,1,fun w => hn (congrArg Subtype.val w)⟩
      have hs : Nat.card (G ⧸ N) < Nat.card G := by
        rw [card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      haveI := quoLow N
      have m : N ≤ A ∨ N ≤ B ∨ N ≤ C ∨ N ≤ D := by
        have t : N ≤ H := inf_le_left
        grind
      have qa : N ≤ A ⊔ N := le_sup_right
      have qb : N ≤ B ⊔ N := le_sup_right
      have qc : N ≤ C ⊔ N := le_sup_right
      have qd : N ≤ D ⊔ N := le_sup_right
      apply bad
      apply Fill.saturated m
      · rw [← qscore qa qb qc qd]
        exact ((ing_iff _ _ _ _).mp (by_order _ _ rfl _ _ _ _)).trans ge
      apply Fill.lift qb qc qd
      apply ih _ (hs.trans_eq e) _ rfl
      rw [qscore qa qb qc qd]
      exact ge.trans (saturate m)
    have v : Minimal A B C D :=
      ⟨tight,aux A (by simp),aux B (by simp),aux C (by simp),aux D (by simp)⟩
    exact bad (v.forced ge)

theorem equality (h : upperCentralSeries G 3 = ⊤) (eq : score A B C D = 0) :
    Fill A B C D := by
  haveI := low_iff.mpr h
  exact rigid_by_order _ G rfl _ _ _ _ eq.ge

end ClassThree
