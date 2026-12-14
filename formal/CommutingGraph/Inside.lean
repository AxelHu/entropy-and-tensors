import CommutingGraph.Exterior

/-! Restricted label averages are averages on a subgroup times the inclusion probability. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable [Fintype V]

lemma inside_sum (J : Subgroup H) (g : (V → H) → ℝ) :
    (∑ f, if inside J f then g f else 0) =
      ∑ f : V → J, g (fun i => (f i).val) := by
  rw [←Finset.sum_filter]
  refine Finset.sum_bij' (fun f h i => (⟨f i,(Finset.mem_filter.mp h).2 i⟩ : J))
    (fun f _ i => (f i).val) (by intros;simp) ?_ (by intros;rfl) (by intros;rfl)
    (by intros;rfl)
  exact fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => (f i).2⟩

lemma inside_mean (J : Subgroup H) (g : (V → H) → ℝ) :
    (𝔼 f, if inside J f then g f else 0) =
      (𝔼 f : V → J, g (fun i => (f i).val)) / J.index ^ Fintype.card V := by
  have he : Fintype.card H = Fintype.card J * J.index := by
    rw [mul_comm,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,J.index_mul_card]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,inside_sum,
    Fintype.card_fun,Fintype.card_fun,he,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,
    mul_pow,div_div]

end CommutingGraph
