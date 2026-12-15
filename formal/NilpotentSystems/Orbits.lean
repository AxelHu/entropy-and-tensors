import NilpotentSystems.Shears
import NilpotentSystems.Response

/-! A uniform coset is a uniformly random translate, without choosing representatives. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {G Y : Type} [Group G] [Fintype G] [Fintype Y] [Nonempty Y]
  [MulAction G Y] [MulAction.IsPretransitive G Y]

lemma transitive_mean (y : Y) (b : Y → ℝ) :
    (𝔼 g : G, b (g • y)) = 𝔼 z, b z := by
  have h₁ (z : Y) : (𝔼 g : G, b (g • z)) = (𝔼 g : G, b (g • y)) := by
    obtain ⟨u,rfl⟩ := MulAction.exists_smul_eq G y z
    apply Fintype.expect_equiv (Equiv.mulRight u)
    intro g
    exact congrArg b (mul_smul g u y).symm
  have h₂ (g : G) : (𝔼 z : Y, b (g • z)) = 𝔼 z, b z :=
    Fintype.expect_equiv (MulAction.toPerm g) _ _ fun _ => rfl
  have e := Finset.expect_comm Finset.univ Finset.univ (fun z (g : G) => b (g • z))
  simpa [h₁,h₂] using e

lemma ratio_orbit (y : Y) (a : G) :
    ratio Y a = chance (MulAction.stabilizer G y) (fun x => x*a*x⁻¹) := by
  rw [ratio,← transitive_mean (G:=G) y]
  apply Fintype.expect_equiv (Equiv.inv G)
  intro x
  simp only [Equiv.inv_apply,inv_inv,MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]

end NilpotentSystems
