import CommutingGraph.Grid

/-! An intermediate subgroup and its small commutator quotient from one period. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable {V : Type*} [DecidableEq V]

def core (K U : Subgroup H) := K ⊔ centralizer (U : Set H)

def Two (K : Subgroup H) := ⁅⁅K,K⁆,K⁆ = ⊥

variable {K U W : Subgroup H}

lemma core_le (h : W ≤ U) : core K U ≤ core K W :=
  sup_le_sup_left (Subgroup.centralizer_le h) K

lemma le_core : K ≤ core K U := le_sup_left

lemma two_comm (h : Two K) {a b : H} (ha : a ∈ ⁅K,K⁆) (hb : b ∈ K) : b * a = a * b :=
  mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp h ha) b hb

lemma core_period [K.Normal] (hu : U ≤ K) : period U (core K U) ⁅U,K⁆ := by
  refine ⟨hu.trans le_core,fun u hu x hx => ?_⟩
  obtain ⟨k,hk,c,hc,rfl⟩ := mem_sup_of_normal_left.mp hx
  have h₁ := mem_centralizer_iff.mp hc u hu
  have h₂ := commutator_le.mp (le_refl ⁅U,K⁆) u hu k hk
  have he : ⁅u,k*c⁆ = ⁅u,k⁆ := by
    simp only [commutatorElement_def,mul_inv_rev]
    have h₃ : c * u⁻¹ * c⁻¹ = u⁻¹ := by
      rw [←(Commute.inv_left (show Commute u c from h₁)).eq,mul_inv_cancel_right]
    calc
      _ = u * k * (c * u⁻¹ * c⁻¹) * k⁻¹ := by group
      _ = _ := by rw [h₃]
  exact he.symm ▸ h₂

lemma fix_derived [K.Normal] {c z : H} (hc : c ∈ centralizer (U : Set H)) (hz : z ∈ ⁅U,K⁆) :
    c * z * c⁻¹ ∈ ⁅U,K⁆ := by
  let α := (MulAut.conj c).toMonoidHom
  have hu : U.map α ≤ U := by
    rintro _ ⟨u,hu,rfl⟩
    change c * u * c⁻¹ ∈ U
    rw [←mem_centralizer_iff.mp hc u hu,mul_inv_cancel_right]
    exact hu
  have hk : K.map α ≤ K := by
    rintro _ ⟨k,hk,rfl⟩
    exact Subgroup.Normal.conj_mem (inferInstance : K.Normal) k hk c
  have h : ⁅U,K⁆.map α ≤ ⁅U,K⁆ := by
    rw [map_commutator];exact commutator_mono hu hk
  exact h ⟨z,hz,rfl⟩

lemma core_stable [K.Normal] (h : Two K) (hu : U ≤ K) : stable (core K U) ⁅U,K⁆ := by
  intro x hx z hz
  obtain ⟨k,hk,c,hc,rfl⟩ := mem_sup_of_normal_left.mp hx
  have he := fix_derived hc hz
  have hc' := two_comm h (commutator_mono hu le_rfl he) hk
  rw [show k * c * z * (k*c)⁻¹ = k * (c * z * c⁻¹) * k⁻¹ by group,hc',mul_inv_cancel_right]
  exact he

lemma core_center [K.Normal] (hu : U ≤ K) (h₁ : core K U = ⊤) (h₂ : ⁅U,K⁆ = ⊥) :
    U ≤ center H := by
  intro u hx
  rw [mem_center_iff]
  intro y
  have hn := (core_period hu).2 u hx y (by rw [h₁];exact mem_top _)
  rw [h₂,mem_bot,commutatorElement_eq_one_iff_mul_comm] at hn
  exact hn.symm

end CommutingGraph
