import SliceDescent.Contraction

/-! Square independence makes every nonzero contraction nonsingular. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {I : Type*} [DecidableEq I] [Fintype I]

def FreeRoots (K : Type*) [Field K] [Algebra K L] (s : I → L) :=
  ∀ x : Chart I K, pack s x = 0 → x = 0

variable {s : I → L} {t : I → K} (h : ∀ i, algebraMap K L (t i) = (s i)^2)
  (hs : FreeRoots K s)

include hs in
lemma rad_nonzero (A : Finset I) : rad s A ≠ 0 := by
  intro h0
  let x : Chart I K := Pi.single A 1
  have h : pack s x = 0 := by
    rw [pack,Fintype.sum_eq_single A]
    · rw [h0,zero_mul]
    · intro B hb
      simp [x,hb]
  have e := congrFun (hs x h) A
  simp [x] at e

include h hs in
theorem nonsingular {x : Chart I K} (hx : x ≠ 0) :
    Function.Injective (flat t x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have he := contraction h (rad_nonzero hs) x y
  have hz (z : Chart I K) : flatten t x y z = 0 := LinearMap.congr_fun hy z
  simp only [hz,map_zero,zero_mul,sum_const_zero] at he
  exact hs y ((mul_eq_zero.mp he.symm).resolve_left (fun e => hx (hs x e)))

include h hs in
theorem cube_full : sr K (form (cube t)) = 2^Fintype.card I := by
  have dim : finrank K (Chart I K) = 2^Fintype.card I := by
    rw [finrank_pi,Fintype.card_finset]
  apply le_antisymm
  · rw [← dim]
    apply one_slot 0
    intro x hx
    apply sum_eq_zero
    intro a _
    rw [prod_eq_zero (mem_univ 0) (by rw [hx]; rfl), mul_zero]
  obtain ⟨B,hB,hc⟩ := optimal K (form_zero (cube t))
  rw [hc,bill,Fin.sum_univ_three]
  by_cases hz : B 0 = ⊥
  · rw [hz]
    have e : cod (⊥ : Submodule K (Chart I K)) = 2^Fintype.card I := by
      simp [cod,dim]
    rw [e]; omega
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hz
  have hm : (B 1).map (flat t x) ≤ (B 2).dualAnnihilator := by
    rintro _ ⟨y,hy,rfl⟩
    apply ((B 2).mem_dualAnnihilator _).mpr
    intro z hz'
    rw [show (flat t x y) z = _ from (flattened t x y z).symm]
    apply hB
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz'
  have e := Submodule.finrank_mono hm
  rw [← (Submodule.equivMapOfInjective _ (nonsingular h hs hx') (B 1)).finrank_eq] at e
  have eg := Subspace.finrank_add_finrank_dualAnnihilator_eq (B 2)
  rw [← dim]
  unfold Chart at *
  unfold cod
  omega

end
end SliceDescent
