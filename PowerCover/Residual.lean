import PowerCover.Bound
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Finite groups separated by homomorphisms into a fixed group. -/
namespace PowerCover
open Subgroup

def Residual (G H : Type*) [Group G] [Group H] :=
  ∀ x : G, x ≠ 1 → ∃ f : G →* H, f x ≠ 1

universe u
def Stable (H : Type u) [Group H] :=
  ∀ (G : Type u) [Group G] [Finite G], Residual G H → Trivial G

variable {G H L : Type*} [Group G] [Group H] [Group L]

lemma residual_of_inj (f : G →* H) (inj : Function.Injective f) : Residual G H :=
  fun _ hx => ⟨f,fun h => hx (inj (h.trans f.map_one.symm))⟩

lemma Residual.trans (h : Residual G H) (k : Residual H L) : Residual G L := by
  intro x hx
  obtain ⟨f,hf⟩ := h _ hx
  obtain ⟨g,hg⟩ := k _ hf
  exact ⟨g.comp f,hg⟩

lemma residual_pi {ι : Type*} : Residual (ι → G) G := by
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨Pi.evalMonoidHom _ i,hi⟩

lemma residual_eval (h : Residual G H) :
    ∃ f : G →* ((G →* H) → H), Function.Injective f := by
  let f : G →* ((G →* H) → H) :=
    MonoidHom.mk' (fun x g => g x) (fun _ _ => funext (fun _ => map_mul _ _ _))
  refine ⟨f,?_⟩
  intro x y e
  by_contra ne
  obtain ⟨g,hg⟩ := h (x*y⁻¹) (mt mul_inv_eq_one.mp ne)
  exact hg (by rw [map_mul,map_inv]; exact mul_inv_eq_one.mpr (congrFun e g))

theorem cyclic_residual [Finite H] (n : ℕ) (hn : n ∣ Monoid.exponent H) :
    Residual (Multiplicative (ZMod n)) H := by
  let f : H → H := id
  have he : Monoid.exponent H ∣ orderOf f :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (fun x => congrFun (pow_orderOf_eq_one f) x)
  let a := f ^ (orderOf f / n)
  have h : Nat.card (zpowers a) = n :=
    by rw [Nat.card_zpowers]; exact orderOf_pow_orderOf_div (orderOf_pos f).ne' (hn.trans he)
  have k := residual_of_inj (zpowers a).subtype (zpowers a).subtype_injective
  suffices e : Residual (Multiplicative (ZMod n)) (zpowers a) from
    e.trans (k.trans residual_pi)
  let t := zmodCyclicMulEquiv (isCyclic_zpowers a)
  have e := residual_of_inj t.toMonoidHom t.injective
  rwa [h] at e

theorem abelian_residual {D : Type*} [CommGroup D] [Finite D] [Finite H]
    (h : ∀ a : D, a ^ Monoid.exponent H = 1) : Residual D H := by
  classical
  obtain ⟨ι,_,n,_,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite D
  intro a ha
  obtain ⟨i,hi⟩ : ∃ i, e a i ≠ 1 := by
    by_contra! hh
    exact ha (e.map_eq_one_iff.mp (funext hh))
  have hn : n i ∣ Monoid.exponent H := by
    let t := e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))
    have ht : orderOf t = n i := by
      simp only [t,MulEquiv.orderOf_eq,orderOf_piMulSingle,orderOf_ofAdd_eq_addOrderOf,
        ZMod.addOrderOf_one]
    rw [← ht]
    exact orderOf_dvd_of_pow_eq_one (h t)
  obtain ⟨g,hg⟩ := cyclic_residual _ hn _ hi
  exact ⟨g.comp ((Pi.evalMonoidHom _ i).comp e.toMonoidHom),hg⟩

end PowerCover
