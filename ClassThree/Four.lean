import ClassThree.Strict
import Mathlib.GroupTheory.PGroup

/-! # Quantization and the case of a fourth lower-central subgroup of prime order -/
namespace ClassThree
open Subgroup
variable {G : Type*} [Group G] {A B C D N : Subgroup G}
open QuotientGroup
open scoped commutatorElement

variable [Finite G] {p : ℕ} [Fact p.Prime]

theorem quantized (pg : IsPGroup p G) (A B C D : Subgroup G) :
    ∃ z : ℤ, score A B C D = z * Real.log p := by
  have aux (H : Subgroup G) : ∃ n : ℤ, wt H = n * Real.log p := by
    obtain ⟨n,hn⟩ := (pg.to_subgroup H).exists_card_eq
    exact ⟨n,by rw [wt,hn,Nat.cast_pow,Real.log_pow,Int.cast_natCast]⟩
  choose u hu using aux
  refine ⟨u (A ⊓ B) + u (A ⊓ C) + u (A ⊓ D) + u (B ⊓ C) + u (B ⊓ D) -
    u A - u B - u (C ⊓ D) - u (A ⊓ B ⊓ C) - u (A ⊓ B ⊓ D),?_⟩
  unfold score
  simp only [hu,Int.cast_add,Int.cast_sub,add_mul,sub_mul]

lemma small_score (pg : IsPGroup p G) (h : score A B C D < Real.log p) : Ing A B C D := by
  have e : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨z,hz⟩ := quantized pg A B C D
  have g : z < 1 := by
    rw [hz] at h
    have t := lt_of_mul_lt_mul_right (h.trans_eq (one_mul (Real.log p)).symm) e.le
    exact_mod_cast t
  apply (ing_iff _ _ _ _).mpr
  rw [hz]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show z ≤ 0 by omega)) e.le

theorem one_step [N.Normal] (pg : IsPGroup p G) (hn : Nat.card N = p)
    (good : Holds (G ⧸ N)) (rigid : Rigid (G ⧸ N)) : Holds G := by
  intro A B C D
  have n : N ≠ ⊥ := by
    intro eq
    rw [eq,card_bot] at hn
    exact (Fact.out : p.Prime).ne_one hn.symm
  apply small_score pg
  simpa only [wt,hn] using strictLossOfRigid A B C D n good rigid

omit [Finite G] in
lemma killFourth [N.Normal] (h : lowerCentralSeries G 3 ≤ N) : Low (G ⧸ N) := by
  constructor
  intro x y
  apply second_iff.mpr
  intro z
  apply mem_center_iff.mpr
  intro w
  obtain ⟨a,rfl⟩ := mk'_surjective N x
  obtain ⟨b,rfl⟩ := mk'_surjective N y
  obtain ⟨c,rfl⟩ := mk'_surjective N z
  obtain ⟨d,rfl⟩ := mk'_surjective N w
  apply Eq.symm
  rw [←commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement,
    ←map_commutatorElement,←map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact h (commutator_mem_commutator
    (commutator_mem_commutator (commutator_mem_commutator (mem_top a) (mem_top b))
      (mem_top c)) (mem_top d))

/-- The indexing of the lower central series in Mathlib starts at 0. -/
theorem fourth_prime (pg : IsPGroup p G) (h : Nat.card (lowerCentralSeries G 3) = p) :
    Holds G := by
  haveI := killFourth (N := lowerCentralSeries G 3) le_rfl
  exact one_step pg h (by_order _ _ rfl) (rigid_by_order _ _ rfl)

end ClassThree
