import BiasSpectrum.Positive

/-! Ordered coefficient arrays and their Kronecker tests. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

abbrev Template (p d : ℕ) (ι : Type) := (Fin d → ι) → ZMod p

variable {p d : ℕ} {ι X A : Type} [AddCommGroup X] [AddCommGroup A]

def Multi (f : (Fin d → X) → A) : Prop :=
  ∀ i, LinearAt (input i) f

def pick (j : Fin d → ι) (x : Fin d → ι → X) : Fin d → X := fun i => x i (j i)

variable [Fintype ι]

def test (c : Template p d ι) (f : (Fin d → X) → ZMod p)
    (x : Fin d → ι → X) := ∑ j, c j * f (pick j x)

omit [Fintype ι] [AddCommGroup X] in
lemma pick_input (j : Fin d → ι) (i : Fin d) (x y : Fin d → ι → X) :
    pick j (input i x y) = input i (pick j x) (pick j y) := by
  funext l
  by_cases h : i = l <;> simp [pick,input,h]

lemma test_multi {f : (Fin d → X) → ZMod p} (hf : Multi f)
    (c : Template p d ι) : Multi (test c f) := by
  intro i x y z
  have ha (j : Fin d → ι) : pick j (y+z) = pick j y + pick j z := rfl
  simp only [test,pick_input,ha,hf i (pick _ _) _ _,mul_add,Finset.sum_add_distrib]

variable [NeZero p] [Fintype X]

def probe (c : Template p d ι) (f : (Fin d → X) → ZMod p) :=
  bias ZMod.stdAddChar (test c f)

lemma probe_pos (hd : 2 ≤ d) {f : (Fin d → X) → ZMod p} (hf : Multi f)
    (c : Template p d ι) : 0 < probe c f :=
  norm_pos_iff.mpr (genuine_nonzero (by simpa using hd)
    (mem_genuine (test_multi hf c)) ZMod.stdAddChar)

lemma probe_value (hd : 0 < d) {f : (Fin d → X) → ZMod p} (hf : Multi f)
    (c : Template p d ι) :
    law (test c f) ZMod.stdAddChar = (probe c f : ℂ) :=
  mean_eq_bias (input_switch ⟨0,hd⟩) (test_multi hf c _) _

variable {S : Type}

def readings (c : S → Template p d ι) : Set (S → ℝ) :=
  {b | ∃ (W : Alphabet) (f : (Fin d → W.obj) → ZMod p), Multi f ∧ b = fun i => probe (c i) f}

lemma realize (c : S → Template p d ι) {f : (Fin d → X) → ZMod p} (hf : Multi f) :
    (fun i => probe (c i) f) ∈ readings c :=
  ⟨{obj := X},f,hf,rfl⟩

lemma readings_pos {c : S → Template p d ι} (hd : 2 ≤ d) :
    ∀ r ∈ readings c, ∀ i, 0 < r i := by
  rintro _ ⟨W,f,hf,rfl⟩ i
  exact probe_pos hd hf _

end WordSpectrum
