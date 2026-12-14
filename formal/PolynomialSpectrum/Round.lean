import PolynomialSpectrum.Rep
import PolynomialSpectrum.Transfer

/-! A uniformly separated prediction can be rounded and made exact. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {N d : ℕ} [NeZero N] {u : Ultrafilter ℕ} {X : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)]

lemma gap {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (h : ¬ Tendsto a u (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in u, δ ≤ a n := by
  by_contra! hh
  apply h
  rw [tendsto_order]
  exact ⟨fun _ ht => Eventually.of_forall fun n => ht.trans_le (ha n),
    fun δ hδ => hh δ hδ⟩

lemma rounding {V : ∀ n, X n →+ X n} {P : ∀ n, X n → ZMod N} (hp : ∀ n, Poly (d+1) (P n))
    {ρ : ℝ} (hρ : 0 < ρ)
    (sep : ∀ a b : ZMod N, a ≠ b → ρ ≤ ‖ZMod.stdAddChar a - ZMod.stdAddChar b‖)
    {g : ∀ n, X n → ℂ} (hg : Rep N d u V g)
    (hb : ∀ᶠ n in u, ∀ x, ‖ZMod.stdAddChar (P n x) - g n x‖ ≤ ρ / 4) :
    ∃ (J : Type) (_ : Fintype J) (Q : ∀ n, X n → J → ZMod N)
      (θ : (J → ZMod N) → ZMod N), (∀ n, Good (V n) d (Q n)) ∧
        ∀ᶠ n in u, ∀ x, P n x = θ (Q n x) := by
  obtain ⟨J,t,Q,φ,hQ,hr⟩ := hg
  choose θ _ hθ using fun v => Finset.exists_min_image Finset.univ
    (fun a : ZMod N => ‖ZMod.stdAddChar a - φ v‖) Finset.univ_nonempty
  refine ⟨J,t,Q,θ,hQ,exact_relation u
    (fun n => (hp n).pair (hQ n).poly.raise) (fun v => v.1 = θ v.2) ?_⟩
  have H := (tendsto_const_nhds (x:=4/ρ)).mul hr
  rw [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => ?_) ?_
  · dsimp
    split <;> norm_num
  filter_upwards [hb] with n hn
  dsimp only [fail]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  split
  · positivity
  next he =>
    let a := ZMod.stdAddChar (P n x)
    let b := ZMod.stdAddChar (θ (Q n x))
    have h₁ : ρ ≤ ‖a - φ (Q n x)‖ + ‖b - φ (Q n x)‖ := by
      refine (sep _ _ he).trans ?_
      rw [norm_sub_rev b]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h₂ : ‖b - φ (Q n x)‖ ≤ ‖a - φ (Q n x)‖ := hθ _ _ (Finset.mem_univ _)
    have h₃ : ‖a - φ (Q n x)‖ ≤ ρ/4 + ‖g n x - φ (Q n x)‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hn x) le_rfl)
    rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
    linarith

end PolynomialSpectrum
