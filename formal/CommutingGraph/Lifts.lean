import CommutingGraph.Obstruction
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.FieldSimp

/-! Commuting lifts give subgroup rows on any model of the central quotient. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

variable {G : Type*} [Group G] {π : G →* H}

lemma swap_lift (hk : π.ker = center G) {a b y : G} (h : π a = π b)
    (ha : Commute a y) : Commute b y := by
  have hz : a⁻¹*b ∈ center G := by
    rw [←hk,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  have hc : Commute y (a⁻¹*b) := mem_center_iff.mp hz y
  simpa using ha.mul_left hc.symm

structure Cover (π : G →* H) : Prop where
  surj : Function.Surjective π
  kernel : π.ker = center G

namespace Cover
variable (E : Cover π)

def rep (x : H) := (E.surj x).choose

lemma lift (x : G) : π (E.rep (π x)) = π x := (E.surj _).choose_spec

def row (x : H) := (centralizer {E.rep x}).map π

lemma row_iff (x y : G) : π y ∈ E.row (π x) ↔ Commute y x := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hc : Commute u (E.rep (π x)) := mem_centralizer_singleton_iff.mp hu
    exact swap_lift E.kernel he (swap_lift E.kernel (E.lift x) hc.symm).symm
  · intro hc
    exact ⟨y,mem_centralizer_singleton_iff.mpr
      (swap_lift E.kernel (E.lift x).symm hc.symm).symm.eq,rfl⟩

def rows : Rows H where
  C := E.row
  loop := by
    intro x;obtain ⟨a,rfl⟩ := E.surj x
    exact (E.row_iff _ _).mpr (Commute.refl _)
  symm := by
    intro x y
    obtain ⟨a,rfl⟩ := E.surj x
    obtain ⟨b,rfl⟩ := E.surj y
    rw [E.row_iff,E.row_iff]
    exact Commute.symm
  unique := by
    intro x he
    obtain ⟨a,rfl⟩ := E.surj x
    rw [←MonoidHom.mem_ker,E.kernel,mem_center_iff]
    intro b
    have hb : π b ∈ E.row (π a) := by rw [he]; exact mem_top _
    exact ((E.row_iff _ _).mp hb).eq

end Cover

theorem center_cover (G : Type*) [Group G] : Cover (QuotientGroup.mk' (center G)) :=
  ⟨QuotientGroup.mk'_surjective _,QuotientGroup.ker_mk' _⟩

variable [Fintype G] [Fintype H]

theorem push_mean (hs : Function.Surjective π) (f : H → ℝ) :
    (𝔼 g, f (π g)) = 𝔼 h, f h := by
  have h (y : H) : (𝔼 x, f (π x * y)) = 𝔼 x, f (π x) := by
    obtain ⟨a,rfl⟩ := hs y
    exact Fintype.expect_equiv (Equiv.mulRight a) _ _ (fun x => congrArg f (map_mul π x a).symm)
  have e (x : G) : (𝔼 y, f (π x * y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.mulLeft (π x)) _ _ (fun _ => rfl)
  have d := Finset.expect_comm Finset.univ Finset.univ (fun x y => f (π x * y))
  simp only [h,e,Finset.expect_const Finset.univ_nonempty] at d
  exact d.symm

end CommutingGraph
