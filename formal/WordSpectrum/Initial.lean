import WordSpectrum.Contract

/-! One scalar coordinate already detects every one-index coefficient array. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p : ℕ} {ι : Type} [Fintype ι] [NeZero p]

def single (p : ℕ) (x : Fin 1 → ZMod p) := x 0

omit [NeZero p] in
lemma single_multi : Multi (single p) := by
  intro i x y z
  have hi : i = 0 := Subsingleton.elim _ _
  simp [hi,input,single]

lemma probe_single (c : Template p 1 ι) : probe c (single p) = mask c := by
  by_cases hc : c = 0
  · simp [probe,bias,mean,test,mask,hc]
  have h (x y : Fin 1 → ι → ZMod p) : input 0 x y = y := by
    funext i; simp [input,Subsingleton.elim i (0 : Fin 1)]
  let f := test c (single p)
  let l : (Fin 1 → ι → ZMod p) →+ ZMod p := packHom f (by
    intro x y; simpa only [h] using test_multi single_multi c 0 0 x y)
  let χ : AddChar (Fin 1 → ι → ZMod p) ℂ := ZMod.stdAddChar.compAddMonoidHom l
  have hn : χ ≠ 0 := by
    intro hχ
    apply hc
    funext j
    let u : Fin 1 → ι → ZMod p := fun _ => Pi.single (j 0) 1
    have he : ZMod.stdAddChar (f u) = 1 := DFunLike.congr_fun hχ u
    have he' := ZMod.injective_stdAddChar (he.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    have heq (i : Fin 1 → ι) : i 0 = j 0 ↔ i = j := by
      refine ⟨?_,fun a => by rw [a]⟩
      intro hij; funext t; rw [Subsingleton.elim t 0]; exact hij
    simpa [f,test,pick,single,u,Pi.single_apply,heq] using he'
  rw [mask,if_neg hc]
  exact norm_eq_zero.mpr (AddChar.expect_eq_zero_iff_ne_zero.mpr hn)

end WordSpectrum
