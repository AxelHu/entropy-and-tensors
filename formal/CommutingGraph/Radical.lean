import CommutingGraph.Tones

/-! Radicals of the commutator pairing against subgroups of the derived group. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable {V : Type*} [DecidableEq V]

variable {K : Subgroup H} {x y z : H}

lemma pair_mem (hx : x ∈ K) (hy : y ∈ K) : ⁅x,y⁆ ∈ ⁅K,K⁆ :=
  commutator_le.mp le_rfl x hx y hy

lemma pair_add (h : Two K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := by
  calc
    _ = ⁅x,y⁆ * (y * ⁅x,z⁆) * y⁻¹ := by simp only [commutatorElement_def];group
    _ = _ := by rw [two_comm h (pair_mem hx hz) hy];group

lemma pair_add' (h : Two K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    ⁅x*y,z⁆ = ⁅y,z⁆ * ⁅x,z⁆ := by
  rw [←commutatorElement_inv z (x*y),pair_add h hz hx hy,mul_inv_rev,
    commutatorElement_inv,commutatorElement_inv]

def radical (h : Two K) (D : Subgroup H) : Subgroup H where
  carrier := {x | x ∈ K ∧ ∀ y ∈ K, ⁅x,y⁆ ∈ D}
  one_mem' := ⟨one_mem _,by intros;simp⟩
  mul_mem' hx hy := by
    refine ⟨K.mul_mem hx.1 hy.1,fun z hz => ?_⟩
    rw [pair_add' h hx.1 hy.1 hz]
    exact D.mul_mem (hy.2 z hz) (hx.2 z hz)
  inv_mem' {x} hx := by
    refine ⟨K.inv_mem hx.1,fun z hz => ?_⟩
    have he := pair_add' h hx.1 (K.inv_mem hx.1) hz
    rw [mul_inv_cancel,show ⁅(1:H),z⁆ = 1 by simp] at he
    rw [eq_inv_of_mul_eq_one_left he.symm]
    exact D.inv_mem (hx.2 z hz)

lemma radical_le (h : Two K) (D : Subgroup H) : radical h D ≤ K := fun _ hx => hx.1

lemma radical_test (h : Two K) (D : Subgroup H) : ⁅radical h D,K⁆ ≤ D :=
  commutator_le.mpr fun _ hx => hx.2

variable [Fintype H]

lemma pair_sum (h : Two K) (χ : Tone ⁅K,K⁆) (hx : x ∈ K) :
    ∑ y ∈ cells K, note χ ⁅x,y⁆ = if x ∈ radical h (silent χ) then (size K:ℂ) else 0 := by
  split
  · next he =>
    rw [Finset.sum_congr rfl (g:=fun _ => (1:ℂ)) fun y hy => (he.2 y (cells_mem.mp hy)).2]
    simp [size]
  next he =>
    have hn : ¬∀ y ∈ K, note χ ⁅x,y⁆ = 1 :=
      fun hy => he ⟨hx,fun y h' => (silent_iff χ (pair_mem hx h')).mpr (hy y h')⟩
    push Not at hn
    obtain ⟨y,hy,hn⟩ := hn
    refine sum_drops K (fun z => note χ ⁅x,z⁆) hy hn fun z hz => ?_
    dsimp only
    rw [pair_add h hx hy hz,note_mul _ (pair_mem hx hy) (pair_mem hx hz)]

end CommutingGraph
