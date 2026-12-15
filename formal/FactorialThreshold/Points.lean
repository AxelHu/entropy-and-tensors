import FactorialThreshold.Loss

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable [Finite K]

def points (H : Submodule K V) : Finset (Dual K V) := by
  letI : Finite (Dual K V) := Module.finite_of_finite K
  letI := Fintype.ofFinite (Dual K V)
  exact univ.filter fun v => v ≠ 0 ∧ H ≤ v.ker

lemma mem_points (v : Dual K V) (H : Submodule K V) :
    v ∈ points H ↔ v ≠ 0 ∧ H ≤ v.ker := by
  unfold points
  simp

lemma card_points (H : Submodule K V) :
    (points H).card = Nat.card K ^ cod H - 1 := by
  letI : Finite (Dual K V) := Module.finite_of_finite K
  letI := Fintype.ofFinite (Dual K V)
  let t := univ.filter fun v : Dual K V => v ∈ H.dualAnnihilator
  have he : points H = t.erase 0 := by
    ext v
    simp only [mem_points,t,mem_erase,mem_filter,mem_univ,true_and,
      Submodule.mem_dualAnnihilator]
    rfl
  have hc : t.card = Nat.card H.dualAnnihilator := by
    change _ = Nat.card {v : Dual K V // v ∈ H.dualAnnihilator}
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hf : finrank K H.dualAnnihilator = cod H := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have := cod_add H
    omega
  rw [he,card_erase_of_mem (show (0 : Dual K V) ∈ t by simp [t]),
    hc,Module.natCard_eq_pow_finrank (K := K),hf]

lemma points_inter (A B : Submodule K V) :
    points A ∩ points B = points (A ⊔ B) := by
  ext v
  simp only [mem_inter,mem_points,sup_le_iff]
  tauto

omit [Finite K] in
lemma point_cod {v : Dual K V} (hv : v ≠ 0) : cod v.ker = 1 := by
  have h1 := v.finrank_range_add_finrank_ker
  have h2 := cod_add v.ker
  have h3 : finrank K v.range ≤ 1 := by
    simpa using Submodule.finrank_mono (le_top : v.range ≤ ⊤)
  have h4 : finrank K v.range ≠ 0 := fun h =>
    hv (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  omega

def shadow (s : Finset (Submodule K V)) := s.biUnion points

lemma point_sub (h : H ∈ s) : points H ⊆ shadow s :=
  fun _ hx => mem_biUnion.mpr ⟨_,h,hx⟩

lemma shadow_sub (s : Finset (Submodule K V)) : shadow s ⊆ points (common s) := by
  intro x hx
  obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hne,ha⟩ := (mem_points ..).mp hx
  exact (mem_points ..).mpr ⟨hne,(common_le hA).trans ha⟩


end FactorialThreshold
end
