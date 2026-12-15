import ExteriorSieve.Circuit

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι]

variable [Fintype V] {P : V →ₗ[K] (ι → W)}

omit [Fintype ι] in
lemma half (g : V →ₗ[K] W) (ng : g ≠ 0) :
    Fintype.card V ≤ 2 * #{v | g v ≠ 0} := by
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! h
    exact ng (LinearMap.ext h)
  have le : #{v | ¬ g v ≠ 0} ≤ #{v | g v ≠ 0} := by
    apply card_le_card_of_injOn (fun v => x + v)
    · intro v hv
      simp only [mem_coe,mem_filter,not_not] at hv
      simp [map_add,hv.2,hx]
    · exact (add_right_injective _).injOn
  have e := card_filter_add_card_filter_not (s := univ) (fun v => g v ≠ 0)
  rw [card_univ] at e
  omega

def supp (f : ι → Alt K W h) := univ.filter (fun i => f i ≠ 0)

def contract (P : V →ₗ[K] (ι → W)) (f : ι → Alt K W (h+1)) (v : V) :
    ι → Alt K W h := fun i => (f i).curryLeft (P v i)

omit [Fintype V] in
lemma Rel.contract {f : ι → Alt K W (h+1)} (hf : Rel P f) (v : V) :
    Rel P (ExteriorSieve.contract P f v) := by
  have e := congrArg (fun b : Alt K V (h+1) => b.curryLeft v)
    (show ∑ i, pull (frame P i) _ (f i) = 0 from hf)
  dsimp only at e
  rw [curry_sum,AlternatingMap.curryLeft_zero,LinearMap.zero_apply] at e
  simp only [pull,LinearMap.coe_mk,AddHom.coe_mk,
    AlternatingMap.curryLeft_compLinearMap] at e
  exact e

lemma survive (sur : ∀ i, Surjective (frame P i)) (f : ι → Alt K W (h+1)) :
    ∃ v, (supp f).card ≤ 2 * (supp (contract P f v)).card := by
  have bound (i : ι) : (if f i ≠ 0 then 1 else 0) * Fintype.card V ≤
      2 * #{v | contract P f v i ≠ 0} := by
    split
    next hi =>
      rw [one_mul]
      apply half ((f i).curryLeft.comp (frame P i))
      intro z
      apply hi
      apply AlternatingMap.ext
      intro x
      obtain ⟨v,hv⟩ := sur i (x 0)
      rw [←cons_tail x,←AlternatingMap.curryLeft_apply_apply,←hv]
      exact DFunLike.congr_fun (DFunLike.congr_fun z v) _
    next => simp
  by_contra! hh
  have le := sum_le_sum (s := univ) fun i _ => bound i
  have hlt := sum_lt_sum_of_nonempty (f := fun v => 2 * (supp (contract P f v)).card)
    (g := fun _ => (supp f).card) univ_nonempty (fun v _ => hh v)
  simp only [←sum_mul,←mul_sum,card_filter] at le
  unfold supp at hlt
  simp only [←mul_sum,sum_const,card_univ,smul_eq_mul,card_filter] at hlt
  rw [sum_comm] at hlt
  rw [mul_comm (Fintype.card V)] at hlt
  exact le.not_gt hlt

/-- A long dependence in any exterior degree gives a bivector dependence
with at least a fixed positive fraction of the original support. -/
lemma Rel.reduce (sur : ∀ i, Surjective (frame P i))
    {f : ι → Alt K W (h+2)} (hf : Rel P f) :
    ∃ g : ι → Alt K W 2, Rel P g ∧ (supp f).card ≤ 2^h * (supp g).card := by
  induction h with
  | zero => exact ⟨f,hf,by simp⟩
  | succ h ih =>
    obtain ⟨v,hv⟩ := survive sur f
    obtain ⟨g,hg,l⟩ := ih (hf.contract v)
    exact ⟨g,hg,hv.trans (by rw [pow_succ', mul_assoc];exact Nat.mul_le_mul_left _ l)⟩

end ExteriorSieve
end
