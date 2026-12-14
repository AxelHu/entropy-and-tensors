import PolynomialSpectrum.Inverse
import PolynomialSpectrum.Cloud

/-! Compressing the nonzero coordinates of a prescribed Fourier profile. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d N : ℕ} [NeZero N] {A X : Type} [AddCommGroup A] [Fintype A]
  [AddCommGroup X] [Fintype X]

abbrev useful (μ : Law A) := {χ : AddChar A ℂ // μ χ ≠ 0}

def zone (μ : Law A) (δ : ℝ) : Set (Law A) := {ν | ∀ χ : useful μ, δ < ‖ν χ.val‖}

lemma zone_open (μ : Law A) (δ : ℝ) : IsOpen (zone μ δ) := by
  simp only [zone,setOf_forall]
  exact isOpen_iInter_of_finite fun χ => isOpen_lt continuous_const (continuous_apply _).norm

lemma zone_self (μ : Law A) : ∃ δ : ℝ, 0 < δ ∧ μ ∈ zone μ δ := by
  cases isEmpty_or_nonempty (useful μ) with
  | inl h => exact ⟨1,zero_lt_one,fun χ => (h.false χ).elim⟩
  | inr h =>
    obtain ⟨χ,_,hχ⟩ := Finset.exists_min_image Finset.univ
      (fun χ : useful μ => ‖μ χ.val‖) Finset.univ_nonempty
    have h' := norm_pos_iff.mpr χ.property
    exact ⟨_,half_pos h',fun ψ => (half_lt_self h').trans_le (hχ ψ (Finset.mem_univ _))⟩

omit [Fintype A] in
lemma zone_stab {μ ν : Law A} {δ : ℝ} (hδ : 0 < δ) (h : ν ∈ zone μ δ) :
    stabilizer ν ≤ stabilizer μ := by
  intro x hx χ hc
  exact hx χ (norm_pos_iff.mp (hδ.trans (h ⟨χ,hc⟩)))

abbrev Code (μ : Law A) (k N : ℕ) := useful μ × Fin k → ZMod N

omit [Fintype A] in
lemma significant (μ : Law A) {δ : ℝ} (hδ : 0 < δ)
    (ann : ∀ a : A, N • a = 0) (d : ℕ) :
    ∃ k : ℕ, ∀ (X : Type) [AddCommGroup X] [Fintype X] (P : X → A),
      Poly (d+1) P → law P ∈ zone μ δ →
      ∃ Q : X → Code μ k N, Poly d Q ∧ ∀ x y, Q x = Q y → P x - P y ∈ stabilizer μ := by
  obtain ⟨k,hk⟩ := inverse N d hδ
  refine ⟨k,?_⟩
  intro X _ _ P hp h
  choose φ hφ using fun χ : useful μ => scalar_char ann χ.val
  have hn (χ : useful μ) : δ ≤ bias ZMod.stdAddChar (fun x => φ χ (P x)) := by
    simp only [bias,mean,hφ]
    exact (h χ).le
  choose R θ hR he using fun χ : useful μ =>
    hk X _ (hp.map (φ χ)) (hn χ)
  let Q (x : X) (p : useful μ × Fin k) := R p.1 x p.2
  refine ⟨Q,poly_pi.mpr fun p => poly_pi.mp (hR p.1) p.2,?_⟩
  intro x y hy χ hχ
  let ψ : useful μ := ⟨χ,hχ⟩
  have e : R ψ x = R ψ y := funext fun j => congrFun hy (ψ,j)
  have ht : φ ψ (P x - P y) = 0 := by rw [map_sub,he ψ x,he ψ y,e,sub_self]
  change ψ.val (P x - P y) = 1
  rw [←hφ,ht,AddChar.map_zero_eq_one]

end PolynomialSpectrum
