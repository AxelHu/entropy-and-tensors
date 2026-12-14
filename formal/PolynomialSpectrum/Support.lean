import PolynomialSpectrum.Coded
import PolynomialSpectrum.Arithmetic

/-! A non-negligible Fourier test is necessary to obstruct a shift of the support. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {u : Ultrafilter ℕ}
  {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  {A : Type} [AddCommGroup A] [Fintype A] [∀ n, Fintype (X n)]
  {P : ∀ n, X n → A} {V : ∀ n, X n →+ X n} {r z : A}

omit [∀ n, AddCommGroup (X n)] [Fintype A] in
lemma law_shift (P : ∀ n, X n → A) (u : Ultrafilter ℕ) (z : A)
    (h : ∀ χ : AddChar A ℂ, ¬Tendsto (fun n => bias χ (P n)) u (𝓝 0) → χ z = 1) :
    Tendsto (fun n => law (P n) - law (fun x => P n x - z)) u (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro χ
  have e (n : ℕ) : law (fun x => P n x - z) χ = law (P n) χ * χ (-z) := by
    simp only [law,mean,sub_eq_add_neg,AddChar.map_add_eq_mul,Finset.expect_mul]
  simp only [Pi.sub_apply,Pi.zero_apply,e]
  by_cases hn : Tendsto (fun n => bias χ (P n)) u (𝓝 0)
  · have h₀ : Tendsto (fun n => law (P n) χ) u (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hn
    simpa using h₀.sub (h₀.mul_const (χ (-z)))
  simp [AddChar.map_neg_eq_inv,h χ hn]

lemma shift_support (hp : ∀ n, Good (V n) (d+1) (P n))
    (h : ∀ χ : AddChar A ℂ, Coded d u V (fun n x => χ (P n x)) → χ z = 1)
    (hr : ∀ᶠ n in u, ∃ x, P n x = r) : ∀ᶠ n in u, ∃ x, P n x = r+z := by
  have hd := law_shift P u z (fun _ hb => h _ (coded_of_bias hp hb))
  by_contra! he
  have ht := ((Complex.continuous_re.comp (atom_cont r)).tendsto _).comp hd
  have h₀ : (atom r (0 : Law A)).re = 0 := by simp [atom]
  have hf : Tendsto (fail (fun n x => P n x ≠ r)) u (𝓝 0) := by
    rw [←h₀]
    apply ht.congr'
    filter_upwards [he] with n hn
    have h' : atom r (law (fun x => P n x - z)) = 0 := by
      rw [atom_law]
      simp [sub_eq_iff_eq_add,hn]
    have ha (μ ν : Law A) : atom r (μ-ν) = atom r μ - atom r ν := by
      simp [atom,mul_sub,Finset.sum_sub_distrib]
    change (atom r (_ - _)).re = _
    rw [ha,h',sub_zero,atom_law]
    have e : (𝔼 x, if P n x = r then (1:ℂ) else 0) =
        ((fail (fun n x => P n x ≠ r) n : ℝ) : ℂ) := by
      rw [fail,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
        Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P n x = r <;> simp [hx]
    rw [e,Complex.ofReal_re]
  obtain ⟨n,⟨x,hx⟩,hn⟩ := (hr.and
    (exact_relation u (fun n => (hp n).poly) (fun a => a ≠ r) hf)).exists
  exact hn x hx

end PolynomialSpectrum
