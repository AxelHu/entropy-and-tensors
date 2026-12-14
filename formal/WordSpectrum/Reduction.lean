import WordSpectrum.Contract
import WordSpectrum.Extra

/-! The contraction identity as an exact average, simultaneously for all templates. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} {X ι : Type} [Fintype ι] [AddCommGroup X]

lemma reduction (c : Template p (d+1) ι) (f : (Fin d → X) → ZMod p)
    (x : Fin (d+1) → ι → ZMod p × X) :
    test c (extra f) x =
      test (contract c (trim p d ι X x).1) f (trim p d ι X x).2 := by
  unfold test
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => ι)),Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [contract,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change c (pre i j) * ((x 0 (pre i j 0)).1 *
    f (fun t => (x t.succ (pre i j t.succ)).2)) =
    c (pre i j) * (x 0 i).1 * f (fun t => (x t.succ (j t)).2)
  simp [pre,mul_assoc]

variable [NeZero p] [Fintype X]

lemma probe_extra (hd : 0 < d) (c : Template p (d+1) ι)
    {f : (Fin d → X) → ZMod p} (hf : Multi f) :
    probe c (extra f) = 𝔼 u, probe (contract c u) f := by
  let g : (ι → ZMod p) × (Fin d → ι → X) → ZMod p :=
    fun z => test (contract c z.1) f z.2
  have h : law (test c (extra f)) = law g := by
    rw [←law_pullback _ trim_surj g]
    exact congrArg law (funext (reduction c f))
  have hj : law g ZMod.stdAddChar = 𝔼 u, law (test (contract c u) f) ZMod.stdAddChar :=
    prod_mean fun z => ZMod.stdAddChar (g z)
  apply Complex.ofReal_injective
  rw [←probe_value (Nat.succ_pos _) (extra_multi hf) c,h,hj]
  simp only [probe_value hd hf,Fintype.expect_eq_sum_div_card,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast]

end WordSpectrum
