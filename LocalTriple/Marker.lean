import LocalTriple.Perm
import LocalTriple.Foot

/-! # Bounding a chart by the destinations of a single marked point -/
namespace LocalTriple
open Subgroup Equiv
noncomputable section
variable {K α : Type*} [Group K]

abbrev Envelop (K α : Type*) := K × Perm α

def keep (K : Type*) [Group K] {α : Type*} (s : Set α) : Subgroup (Envelop K α) :=
  (preserve s).comap (MonoidHom.snd K _)

lemma kept {s : Set α} {f : Envelop K α} :
    f ∈ keep K s ↔ ∀ v, f.2 v ∈ s ↔ v ∈ s := Iff.rfl

lemma keep_add {s : Set α} {f : Envelop K α} (h : f ∈ keep K s)
    {p : α} (hp : f.2 p = p) : f ∈ keep K (insert p s) := by
  intro v
  have e : f.2 v = p ↔ v = p := by
    conv_lhs => rw [←hp,f.2.injective.eq_iff]
  change f.2 v ∈ insert p s ↔ v ∈ insert p s
  rw [Set.mem_insert_iff,Set.mem_insert_iff,e,kept.mp h]

lemma keep_del {s : Set α} {f : Envelop K α} (h : f ∈ keep K s)
    {p : α} (hp : f.2 p = p) : f ∈ keep K (s \ {p}) := by
  intro v
  have e : f.2 v = p ↔ v = p := by
    conv_lhs => rw [←hp,f.2.injective.eq_iff]
  change f.2 v ∈ s ∧ f.2 v ≠ p ↔ v ∈ s ∧ v ≠ p
  exact and_congr (kept.mp h v) (not_congr e)

lemma keep_swap [DecidableEq α] (K : Type*) [Group K] {s : Set α} {p q : α} (h : p ∈ s ↔ q ∈ s) :
    ((1:K),Equiv.swap p q) ∈ keep K s := by
  apply kept.mpr
  intro v
  change Equiv.swap p q v ∈ s ↔ v ∈ s
  by_cases hp : v = p
  · subst v;rw [Equiv.swap_apply_left];exact h.symm
  by_cases hq : v = q
  · subst v;rw [Equiv.swap_apply_right];exact h
  rw [Equiv.swap_apply_of_ne_of_ne hp hq]

lemma marker [Finite α] (A D : Subgroup (Envelop K α)) (s : Set α)
    (p : α) (hs : A ≤ keep K s) (hp : p ∈ s)
    (h : ∀ f ∈ A, f.2 p = p → f ∈ D) : (foot A D).ncard ≤ s.ncard := by
  have witness (z : foot A D) : ∃ f ∈ A, (QuotientGroup.mk f : _ ⧸ D) = z.val := z.property
  choose f mem eq using witness
  let v : foot A D → s := fun z => ⟨(f z).2 p,(kept.mp (hs (mem z)) _).mpr hp⟩
  have inj : Function.Injective v := by
    intro z w e
    have ec : (f z).2 p = (f w).2 p := congrArg Subtype.val e
    apply Subtype.ext
    rw [←eq z,←eq w,QuotientGroup.eq]
    apply h _ (A.mul_mem (A.inv_mem (mem z)) (mem w))
    change (f z).2.symm ((f w).2 p) = p
    rw [←ec,Equiv.symm_apply_apply]
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective v inj

end
end LocalTriple
