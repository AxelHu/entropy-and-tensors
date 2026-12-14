import BiasSpectrum.Extension

/-! Actual laws lift through every quotient. In arity at least two
they have no zero Fourier coordinates, so convolution is cancellative. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable {B : Type} [AddCommGroup B] {π : A →+ B}

lemma genuine_lift [Nonempty κ] [Fintype A] (hπ : Function.Surjective π)
    {ν : Law B} (hν : ν ∈ genuine κ B) :
    ∃ μ ∈ genuine κ A, forward π μ = ν := by
  obtain ⟨X,f,hf,rfl⟩ := hν
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have ha : ∀ z : A, Fintype.card A • z = 0 := fun _ => card_nsmul_eq_zero
  have hb : ∀ z : B, Fintype.card A • z = 0 := by
    intro z
    obtain ⟨a,rfl⟩ := hπ z
    rw [←map_nsmul,ha,map_zero]
  obtain ⟨n,v,hv,he⟩ := Free.free_inputs hb (full_atom hf)
  obtain ⟨g,hg,he'⟩ := Free.lift_atom π hπ ha hv
  refine ⟨law g,mem_genuine (fun i => hg.1 i (Finset.mem_univ _)),?_⟩
  exact (congrArg law (funext he')).trans he

lemma genuine_nonzero (hk : 2 ≤ Fintype.card κ) {μ : Law A} (hμ : μ ∈ genuine κ A)
    (χ : AddChar A ℂ) : μ χ ≠ 0 := by
  obtain ⟨X,f,hf,rfl⟩ := hμ
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card κ from hk)
  have hz : fiber (hf i) χ 0 = 0 := by
    ext y
    let z := input i 0 y
    have he : input j z 0 = z := by
      funext k
      by_cases h : j = k
      · subst k;simp [z,input,hij]
      · simp [input,h]
    have hh := hf j z 0 0
    rw [zero_add,he] at hh
    have h : f z = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
    change χ (f z) = 1
    rw [h,χ.map_zero_eq_one]
  change mean χ f ≠ 0
  rw [mean_fiber (input_switch i) (hf i),Fintype.expect_eq_sum_div_card]
  simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩)) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma genuine_cancel (hk : 2 ≤ Fintype.card κ) {μ : Law A} (hμ : μ ∈ genuine κ A) :
    Function.Injective (fun ν => μ * ν) := by
  intro ν σ e
  funext χ
  exact mul_left_cancel₀ (genuine_nonzero hk hμ χ) (congrFun e χ)

#print axioms genuine_cancel
#print axioms genuine_lift

end
end BiasSpectrum
