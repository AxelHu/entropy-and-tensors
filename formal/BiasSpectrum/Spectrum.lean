import BiasSpectrum.Conductor
import BiasSpectrum.Fixed

/-! Scalar phases are genuine laws evaluated at arbitrary characters.
This formulation does not require a fixed target or denominator. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


def phases (κ : Type) [DecidableEq κ] [Fintype κ] : Set ℝ :=
  {r | ∃ (A : Alphabet) (χ : AddChar A.obj ℂ), ∃ μ ∈ genuine κ A.obj, coeff χ μ = r}

lemma phases_mem (χ : AddChar A ℂ) [Fintype A] {μ : Law A} (hμ : μ ∈ genuine κ A) :
    coeff χ μ ∈ phases κ := ⟨{obj:=A},χ,μ,hμ,rfl⟩

lemma phases_interval : closure (phases κ) ⊆ Icc 0 1 := by
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨A,χ,_,⟨X,f,hf,rfl⟩,rfl⟩
  exact ⟨norm_nonneg _,law_le f χ⟩

lemma phases_positive (hk : 2 ≤ Fintype.card κ) {r : ℝ} (hr : r ∈ phases κ) : 0 < r := by
  obtain ⟨A,χ,μ,hμ,rfl⟩ := hr
  exact norm_pos_iff.mpr (genuine_nonzero hk hμ χ)

variable [Nonempty κ] {d : ℕ}

lemma slice_covered (hk : Fintype.card κ = d+2) (p : ℕ) [Fact p.Prime] :
    Prime.slice p d ⊆ closure (phases κ) := by
  let χ := ZMod.stdAddChar (N:=p)
  have hn : χ ≠ 0 := by
    intro he;exact one_ne_zero (ZMod.injective_stdAddChar (N:=p)
      ((DFunLike.congr_fun he 1).trans (DFunLike.congr_fun he 0).symm))
  have hc : Continuous (fun μ : Law (ZMod p) => (μ χ).re) :=
    Complex.continuous_re.comp (continuous_apply χ)
  have hm : MapsTo (fun μ : Law (ZMod p) => (μ χ).re) (genuine κ (ZMod p)) (phases κ) := by
    rintro _ ⟨X,f,hf,rfl⟩
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    have e : (law f χ).re = coeff χ (law f) := by
      exact (congrArg Complex.re (mean_eq_bias (input_switch i) (hf i) χ)).trans
        (Complex.ofReal_re _)
    change (law f χ).re ∈ phases κ
    rw [e]
    exact phases_mem χ (mem_genuine hf)
  intro x hx
  have h : Prime.line p x ∈ laws κ (ZMod p) := by
    rw [laws_reindex (Fintype.equivFinOfCardEq hk).symm];exact hx
  simpa only [Prime.line,if_neg hn,Complex.ofReal_re] using hm.closure hc h

theorem phases_lower (hk : Fintype.card κ = d+2) :
    (0:ℝ) ∈ stage (closure (phases κ)) (ω^(d:Rank)) :=
  stage_mono (slice_covered hk 2) _ (Prime.slice_last 2 d)

lemma common_target {ε : ℝ} (hε : 0 < ε) (hN : conductor (Fintype.card κ) ε = N) :
    Ioi ε ∩ phases κ ⊆ coeff ZMod.stdAddChar '' genuine κ (ZMod N) := by
  rintro _ ⟨hr,A,χ,_,⟨X,f,hf,rfl⟩,rfl⟩
  haveI : NeZero (Fintype.card A.obj) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨n,g,hg,he⟩ := Free.free_inputs
    (fun a : A.obj => (show Fintype.card A.obj • a = 0 from card_nsmul_eq_zero)) (full_atom hf)
  have hb : ε ≤ bias χ g := by
    change ε ≤ coeff χ (law g);rw [he];exact le_of_lt hr
  have hk : (full κ).val.card = Fintype.card κ := Finset.card_univ
  have hn := conductor_bound χ hg hε hb hk
  rw [hN] at hn
  rw [← he]
  exact convert_phase (fun i => hg.1 i (Finset.mem_univ _)) χ hn

lemma spectrum_window (h : FieldInverse κ) (hk : Fintype.card κ = d+2)
    (x : ℝ) (hx : 0 < x) : Nonempty (Window x (closure (phases κ)) (ω^(d:Rank))) := by
  let ε := x/2
  have hε : 0 < ε := by unfold ε;positivity
  let q := conductor (Fintype.card κ) ε
  haveI : NeZero q := ⟨(conductor_pos _ _).ne'⟩
  let χ := ZMod.stdAddChar (N:=q)
  have hc : IsClosed (coeff χ '' laws κ (ZMod q)) :=
    ((laws_compact (by omega : 2 ≤ Fintype.card κ)).image
      (show Continuous (coeff χ) from (continuous_apply χ).norm)).isClosed
  apply faithful_window h hk (χ:=χ) ZMod.injective_stdAddChar isOpen_Ioi (show x ∈ Ioi ε from half_lt_self hx)
  exact local_close isOpen_Ioi hc ((common_target hε (N:=q) rfl).trans (image_mono subset_closure))

/-- The three scalar conclusions of Eberhard's Problem 4.3.
k = d+2. The only external structural input is FieldInverse. -/
theorem bias_spectrum (h : FieldInverse κ) (hk : Fintype.card κ = d+2) :
    (∀ x ∈ closure (phases κ), ∃ r : ℚ, (r:ℝ) = x) ∧
    stage (closure (phases κ)) (ω^(d:Rank)) = {0} ∧
    (closure (phases κ)).WellFoundedOn (· > ·) :=
  scalar_result phases_interval isClosed_closure
    (fun x _ hx => spectrum_window h hk x hx) (phases_lower hk)

#print axioms phases_lower
#print axioms common_target
#print axioms bias_spectrum

end
end BiasSpectrum
