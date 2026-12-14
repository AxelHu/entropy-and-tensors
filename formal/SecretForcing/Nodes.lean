import SecretForcing.Central
import SecretForcing.Transfer

/-! # Twisted cosets on a finite p-group -/
namespace SecretForcing.Group
open Subgroup
noncomputable section
variable {G : Type*} [Group G] {p : ℕ}

abbrev Node (G : Type*) [Group G] := {N : Subgroup G // N.Normal}
abbrev Place (G : Type*) [Group G] := Option (Node G × Bool)
def ordinary (i : Node G) : Place G := some (i,false)
def twisted (i : Node G) : Place G := some (i,true)

local instance nodeNormal (i : Node G) : i.val.Normal := i.property

variable [Fact p.Prime] [Finite G] (hg : IsPGroup p G)

def symbol (i : Node G) : Pin p (G ⧸ i.val) :=
  Classical.choice (exists_pin (hg.of_surjective _ (QuotientGroup.mk'_surjective i.val)))

def parent (i : Node G) : Node G :=
  ⟨(symbol hg i).put.range.comap (QuotientGroup.mk' i.val),
    (symbol hg i).normal.comap _⟩

def level (i : Node G) : ℕ :=
  (hg.of_surjective _ (QuotientGroup.mk'_surjective i.val)).exists_card_eq.choose

lemma power (i : Node G) : i.val.index = p ^ level hg i := by
  rw [index_eq_card]
  exact (hg.of_surjective _ (QuotientGroup.mk'_surjective i.val)).exists_card_eq.choose_spec

lemma positive (i : Node G) (hi : level hg i ≠ 0) : Nontrivial (G ⧸ i.val) := by
  apply QuotientGroup.nontrivial_iff.mpr
  intro h
  apply hi
  apply Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le
  simpa only [pow_zero] using (power hg i).symm.trans (index_eq_one.mpr h)

lemma lower (i : Node G) (hi : level hg i ≠ 0) :
    level hg i = level hg (parent hg i) + 1 := by
  apply Nat.pow_right_injective (Fact.out : Nat.Prime p).two_le
  change p ^ level hg i = p ^ (level hg (parent hg i) + 1)
  rw [pow_succ,← power,← power]
  change i.val.index = ((symbol hg i).put.range.comap (QuotientGroup.mk' i.val)).index * p
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),index_eq_card]
  simpa only [(symbol hg i).card (positive hg i hi)]
    using (index_mul_card (symbol hg i).put.range).symm

def kernels : Place G → Subgroup (G × Key p)
  | none => secret G p
  | some (i,false) => i.val.prod ⊤
  | some (i,true) => (twist (QuotientGroup.mk' i.val) (symbol hg i)).ker

theorem normal (l : Place G) : (kernels hg l).Normal := by
  rcases l with _|⟨i,_|_⟩
  · exact (inferInstance : (secret G p).Normal)
  · exact (inferInstance : (i.val.prod (⊤ : Subgroup (Key p))).Normal)
  · exact MonoidHom.normal_ker _

lemma pair (i : Node G) (hi : level hg i ≠ 0) :
    kernels hg (ordinary i) ⊓ kernels hg (twisted i) ≤ kernels hg none := by
  have h := pair_qualified (QuotientGroup.mk' i.val) (symbol hg i) (positive hg i hi)
  rw [QuotientGroup.ker_mk'] at h
  exact h

lemma from_twisted (i : Node G) :
    kernels hg (twisted i) ≤ kernels hg (ordinary (parent hg i)) :=
  twist_parent (QuotientGroup.mk' i.val) (symbol hg i)

lemma from_ordinary (i : Node G) :
    kernels hg (ordinary i) ≤ kernels hg (ordinary (parent hg i)) := by
  intro z hz
  have h : (QuotientGroup.mk' i.val) z.1 = 1 := (QuotientGroup.eq_one_iff _).mpr hz.1
  exact ⟨⟨1,(map_one _).trans h.symm⟩,mem_top _⟩

end
end SecretForcing.Group
