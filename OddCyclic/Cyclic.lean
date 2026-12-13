import ClassThree.Score
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Distributivity in a cyclic projection -/
namespace OddCyclic
open Subgroup ClassThree
variable {F : Type*} [CommGroup F] [Finite F]

lemma balance (A B : Subgroup F) : wt (A ⊔ B) + wt (A ⊓ B) = wt A + wt B := by
  unfold wt
  rw [← Real.log_mul (pos _).ne' (pos _).ne',← Real.log_mul (pos _).ne' (pos _).ne',
      ← Nat.cast_mul,← Nat.cast_mul,inter_card]

lemma distribute [IsCyclic F] (A B C : Subgroup F) :
    A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rintro x ⟨hx,hx'⟩
  let L := B ⊔ C
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := L)
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hg ⟨x,hx'⟩)
  have e : (g:F)^n = x := congrArg Subtype.val hn
  obtain ⟨b,hb,c,hc,h⟩ := mem_sup.mp g.property
  have both (y : F) (hy : y ∈ L) : y^n ∈ A := by
    obtain ⟨m,hm⟩ := (Submonoid.mem_powers_iff _ _).mp (hg ⟨y,hy⟩)
    have eq : (g:F)^m = y := congrArg Subtype.val hm
    rw [←eq,←pow_mul,Nat.mul_comm,pow_mul,e]
    exact A.pow_mem hx _
  exact mem_sup.mpr ⟨b^n,⟨both b ((show B ≤ L from le_sup_left) hb),
    B.pow_mem hb _⟩,c^n,⟨both c ((show C ≤ L from le_sup_right) hc),
    C.pow_mem hc _⟩,by rw [←mul_pow,h,e]⟩

end OddCyclic
