import PricedCover.Avoid

/-! A cheap label on replicated vertices gives an exact price on the
base instance. The exceptional budget only needs to beat one box. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable {Q s : ℕ}

lemma many_small (hs : s ≤ Q) (a : Fin Q → ℕ) :
    ∃ r : Fin s → Fin Q, Injective r ∧
      ∀ j, a (r j) ≤ (∑ v, a v) / (Q+1-s) := by
  let b := (∑ v, a v) / (Q+1-s)
  let W := univ.filter (fun v => a v ≤ b)
  let D := univ.filter (fun v => ¬ a v ≤ b)
  have len : W.card + D.card = Q := by
    unfold W D
    rw [card_filter_add_card_filter_not,card_fin]
  have small : s ≤ W.card := by
    by_contra! n
    have h : (Q+1-s) * (b+1) ≤ ∑ v, a v := by
      apply le_trans (Nat.mul_le_mul_right _ (show Q+1-s ≤ D.card by omega))
      rw [←Nat.cast_id D.card,←nsmul_eq_mul,←sum_const]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=a) (subset_univ D) (by simp))
      exact sum_le_sum fun v hv => Nat.succ_le_of_lt (not_le.mp (mem_filter.mp hv).2)
    exact not_le.mpr (Nat.lt_mul_div_succ _ (by omega : 0 < Q+1-s)) h
  let e := (Fintype.equivFin W).symm
  let f := Fin.castLE (show s ≤ Fintype.card W by simpa using small)
  refine ⟨fun j => (e (f j)).val,?_,fun j => (mem_filter.mp (e (f j)).property).2⟩
  exact Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective _))

lemma charge_all {J U : Type} [Fintype J] [Fintype U] (f : J → U)
    (inj : Injective f) (b : U → ℕ) (h : ∀ j, 0 < b (f j)) :
    Fintype.card J ≤ ∑ u, b u := by
  classical
  have cc : Fintype.card J = ∑ _ ∈ univ.image f, 1 := by
    rw [sum_const,card_image_of_injective _ inj,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
  rw [cc]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=b) (subset_univ (univ.image f)) (by simp))
  apply sum_le_sum
  intro u hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  exact h j

def blow (Q : ℕ) (c : (I → V) → ℕ) (e : I → V × Fin Q) := c fun i => (e i).1

def quantile (s : ℕ) (a : I → V × Fin Q → ℕ) (i : I) (v : V) :=
  (∑ j, a i (v,j)) / (Q+1-s)

lemma quantile_cost [Fintype V] (s : ℕ) (a : I → V × Fin Q → ℕ) (i : I) :
    (Q+1-s) * (∑ v, quantile s a i v) ≤ ∑ u, a i u := by
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun _ _ => Nat.mul_div_le _ _

variable [Fintype I] [DecidableEq I] [Fintype V]

theorem replica_cover (c : (I → V) → ℕ) (F : Family I) (hs : s ≤ Q)
    {a : I → V × Fin Q → ℕ} {b : (I → V × Fin Q) → ℕ}
    (h : Pays F (blow Q c) a b) (small : (∑ e, b e) < s^(Fintype.card I)) :
    Covers F c (quantile s a) := by
  intro e
  by_contra! bad
  choose r inj lo using fun i => many_small hs (fun j => a i (e i,j))
  let lift := fun (t : I → Fin s) i => (e i,r i (t i))
  have li : Injective lift := by
    intro t u eq
    exact funext fun i => inj i (Prod.mk.inj (congrFun eq i)).2
  have pos (t : I → Fin s) : 0 < b (lift t) := by
    have g : gain F (fun i => a i (lift t i)) ≤ gain F (fun i => quantile s a i (e i)) :=
      gain_monotone F (fun i => lo i (t i))
    have y : c e ≤ gain F (fun i => a i (lift t i)) + b (lift t) := h (lift t)
    omega
  have q := charge_all _ li _ pos
  rw [Fintype.card_fun,Fintype.card_fin] at q
  exact not_le.mpr small q

end
end PricedCover
