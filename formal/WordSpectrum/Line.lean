import WordSpectrum.Tower
import BiasSpectrum.Slice

/-! Prime-field Kronecker laws on the line of common nontrivial Fourier coefficients. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} [Fact p.Prime] {X ι : Type} [Fintype X] [AddCommGroup X] [Fintype ι]

lemma faithful {χ : AddChar (ZMod p) ℂ} (hχ : χ ≠ 0) {x : ZMod p} :
    χ x = 1 ↔ x = 0 := by
  refine ⟨fun he => ?_,by rintro rfl; exact χ.map_zero_eq_one⟩
  by_contra hx
  apply hχ
  ext y
  change χ y = 1
  have h := χ.map_nsmul_eq_pow (y/x).val x
  simpa [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hx,he] using h

lemma probe_line (hd : 0 < d) (c : Template p d ι) {f : (Fin d → X) → ZMod p}
    (hf : Multi f) : law (test c f) = Prime.line p (probe c f) := by
  funext χ
  by_cases hχ : χ = 0
  · simp [hχ,law_zero,Prime.line]
  rw [Prime.line,if_neg hχ,←probe_value hd hf c]
  let i : Fin d := ⟨0,hd⟩
  let h := test_multi hf c i
  unfold law
  rw [mean_fiber (input_switch i) h χ,mean_fiber (input_switch i) h ZMod.stdAddChar]
  apply Finset.expect_congr rfl
  intro x _
  have hv : fiber h χ x = 0 ↔ fiber h ZMod.stdAddChar x = 0 := by
    constructor
    · intro ha;ext y
      have hz : test c f (input i x y) = 0 := (faithful hχ).mp (DFunLike.congr_fun ha y)
      change ZMod.stdAddChar (test c f (input i x y)) = 1
      rw [hz,AddChar.map_zero_eq_one]
    · intro ha;ext y
      have hz : test c f (input i x y) = 0 :=
        ZMod.injective_stdAddChar ((DFunLike.congr_fun ha y).trans ZMod.stdAddChar.map_zero_eq_one.symm)
      change χ (test c f (input i x y)) = 1
      rw [hz,AddChar.map_zero_eq_one]
  simp only [hv]

end WordSpectrum
