import QuadraticTPP.Ramification

/-! A sum of Gaussian type cannot have all its squared absolute values too divisible. -/
namespace QuadraticTPP

theorem Fourier {p s : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → ℂ)
    (ha : ∀ i j, a i j ^ (p^(s+1)) = 1)
    (hs : ∑ i, ∑ j, a i j = ↑(p^s : ℕ)) :
    ∃ i, ¬ ∃ c : ℕ, (∑ j, a i j) * (∑ j, (a i j)⁻¹) =
      (↑(p^s : ℕ) : ℂ)^2 * p * c := by
  classical
  by_contra! h
  obtain ⟨ζ, σ, φ, hj, hz, hv, hp, he, hd, hg⟩ :=
    @ramified p s _ (CyclotomicField (p^(s+1)) ℚ) _ _ (CyclotomicField.isCyclotomicExtension _ _)
  choose n _ hn using fun i j => (hz.map_of_injective hj).eq_pow_of_pow_eq_one (ha i j)
  apply obstruction σ hp he hd hg (fun i => ∑ j, ζ ^ (n i j))
  · apply hj
    simp only [map_sum, map_pow, hn, map_natCast]
    exact hs
  · intro i
    obtain ⟨c, hc⟩ := h i
    use c
    apply hj
    simp only [map_mul, map_natCast, map_sum, map_pow, hv, inv_pow, hn]
    exact hc

end QuadraticTPP
