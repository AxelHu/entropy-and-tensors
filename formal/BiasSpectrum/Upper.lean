import BiasSpectrum.Base
import BiasSpectrum.Scalar

/-! Upper bounds for all genuine laws and all faithful scalar images.
Only the prime-field partition-rank theorem enters as a hypothesis. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable [Nonempty κ] [Fintype A] {d : ℕ}

theorem laws_compact (hk : 2 ≤ Fintype.card κ) : IsCompact (laws κ A) := by
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  unfold laws
  rw [← Base.exact_entry (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)) hk]
  exact Model.compact _

theorem laws_represent (h : FieldInverse κ) (hk : 2 ≤ Fintype.card κ)
    (ann : ∀ a : A, N • a = 0) (μ : Law A) (hμ : μ ∈ laws κ A) :
    (∃ M : Model κ A N, M.center = μ) ∧ MinimumAt below (laws κ A) μ := by
  have e : laws κ A = closure (Base.entry κ ann).actual := by
    rw [Base.exact_entry ann hk];rfl
  rw [e] at hμ ⊢
  exact ((Base.entry κ ann).limit_laws (field_steps h)).1 _ hμ

theorem laws_upper (h : FieldInverse κ) (hk : Fintype.card κ = d+2)
    {μ : Law A} {j : ℕ} (hμ : μ ∈ stage (laws κ A) (ω^(d:Rank)*j)) :
    j ≤ primeLength (Fintype.card (stabilizer μ)) := by
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let ann := fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)
  unfold laws at hμ
  rw [←Base.exact_entry ann (show 2 ≤ Fintype.card κ by omega)] at hμ
  exact Model.stage_stabilizer _ (field_steps h) (Base.faithful κ ann) hk hμ

lemma faithful_zero (h : FieldInverse κ) (hk : Fintype.card κ = d+2)
    {χ : AddChar A ℂ} (hχ : Function.Injective χ)
    {μ : Law A} (hμ : μ ∈ stage (laws κ A) (ω^(d:Rank))) : μ χ = 0 := by
  by_contra hn
  have he : stabilizer μ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hχ ((hx χ hn).trans χ.map_zero_eq_one.symm)
  have hh := laws_upper h hk (μ:=μ) (j:=1) (by simpa using hμ)
  rw [he] at hh
  simp at hh

def coeff (χ : AddChar A ℂ) (μ : Law A) : ℝ := ‖μ χ‖

lemma coeff_rational (h : FieldInverse κ) (hk : 2 ≤ Fintype.card κ)
    (χ : AddChar A ℂ) {μ : Law A} (hμ : μ ∈ laws κ A) :
    ∃ r : ℚ, (r:ℝ) = coeff χ μ := by
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨⟨M,rfl⟩,_⟩ := laws_represent h hk (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)) μ hμ
  obtain ⟨i⟩ := (inferInstance : Nonempty κ)
  exact bias_rational (incident_switch i) (M.linear i) χ

theorem faithful_window (h : FieldInverse κ) (hk : Fintype.card κ = d+2)
    {χ : AddChar A ℂ} (hχ : Function.Injective χ) {C O : Set ℝ} {x : ℝ}
    (ho : IsOpen O) (hx : x ∈ O) (hc : O ∩ C ⊆ coeff χ '' laws κ A) :
    Nonempty (Window x C (ω^(d:Rank))) := by
  have hk' : 2 ≤ Fintype.card κ := by omega
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  refine ⟨{
    X := Law A
    topology := inferInstance
    t2 := inferInstance
    L := laws κ A
    coeff := coeff χ
    O := O
    compact := laws_compact hk'
    continuous := (continuous_apply χ).norm
    open_O := ho
    mem_O := hx
    local_cover := hc
    rational := fun _ hμ => coeff_rational h hk' χ hμ
    minimum := ?_
    terminal := fun _ hμ => norm_eq_zero.mpr (faithful_zero h hk hχ hμ) }⟩
  intro μ hμ
  have hm := (laws_represent h hk' (fun a : A => (show Fintype.card A • a = 0 from card_nsmul_eq_zero)) μ hμ).2
  exact hm.mono (fun _ he hy => he hy χ)

#print axioms laws_upper
#print axioms faithful_window

end
end BiasSpectrum
