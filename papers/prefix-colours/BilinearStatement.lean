import PrefixColours

open Finset Module Filter

namespace PrefixColourTests

/-- The same density and cutoff work for every prefix space and every
allowed quotient. The spaces may be chosen after the prefix size. -/
theorem uniform_bilinear_fraction (d : ℕ→ℕ)
    (bdd : IsBoundedUnder (·≤·) atTop (fun n => (d n:ℝ)/n))
    (gap : limsup (fun n => (d n:ℝ)/n) atTop<Real.sqrt 2) :
    ∃ δ : ℝ, 0<δ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (F V W T J : Type*) [Field F] [DecidableEq J]
        [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
        [AddCommGroup T] [Module F T] [FiniteDimensional F T],
      ∀ (B : V→ₗ[F] V→ₗ[F] W), (∀ x y,B x y=0 → x=0 ∨ y=0) →
      ∀ (left right : ℕ→V),
        LinearIndependent F (fun i : PrefixColours.pts N => left i.val) →
        LinearIndependent F (fun i : PrefixColours.pts N => right i.val) →
        (∀ n≤N,finrank F (PrefixColours.Bilinear.prefixSpan B left right n)≤d n) →
      ∀ (q : W→ₗ[F] T) (b : Basis J F T), (finrank F q.ker:ℝ)≤δ*N/2 →
        δ*(N:ℝ)^2≤(((PrefixColours.square N).filter (fun z =>
          2≤(b.repr (q (B (left z.1) (right z.2)))).support.card)).card:ℝ) :=
  PrefixColours.Bilinear.uniform_fraction d bdd gap

/-- A fixed positive density of basis products has at least two
nonzero output coordinates in every sufficiently large prefix if
the dimension ratio is strictly below √2. The real limsup is
assumed bounded above in the usual sense. -/
theorem bilinear_fraction {F V W T J : Type*} [Field F] [DecidableEq J]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    (d : ℕ→ℕ)
    (bdd : IsBoundedUnder (·≤·) atTop (fun n => (d n:ℝ)/n))
    (gap : limsup (fun n => (d n:ℝ)/n) atTop<Real.sqrt 2) :
    ∃ δ : ℝ, 0<δ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (B : V→ₗ[F] V→ₗ[F] W), (∀ x y,B x y=0 → x=0 ∨ y=0) →
      ∀ (left right : ℕ→V),
        LinearIndependent F (fun i : PrefixColours.pts N => left i.val) →
        LinearIndependent F (fun i : PrefixColours.pts N => right i.val) →
        (∀ n≤N,finrank F (PrefixColours.Bilinear.prefixSpan B left right n)≤d n) →
      ∀ (q : W→ₗ[F] T) (b : Basis J F T), (finrank F q.ker:ℝ)≤δ*N/2 →
        δ*(N:ℝ)^2≤(((PrefixColours.square N).filter (fun z =>
          2≤(b.repr (q (B (left z.1) (right z.2)))).support.card)).card:ℝ) :=
  PrefixColours.Bilinear.eventual_fraction d bdd gap

end PrefixColourTests
