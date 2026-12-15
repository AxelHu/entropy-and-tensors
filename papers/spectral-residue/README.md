<!-- 65 tensors -->
# Spectral reduction and hidden phases in doubled codes

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SpectralResidue.lean) · [Modules](../../formal/SpectralResidue/)

A placed-tensor functional over a nonarchimedean field has an ordinary
generic and an ordinary residue functional. Its positive-scale values
on a primitive tensor are squeezed between the two. We identify the
gap for finite abelian codes with quadratic phase: it is the Gaussian
cut integral of a prime valuation of a character-image order.

Even all placements, primes and scales together can miss an exponential
obstruction to conversion. Read a prime-field linear code with every
coordinate copied to **two separate parties**.

- Exact phase removal by product linear maps with a finite pure catalyst
  on any power is possible exactly when one copy already admits local
  diagonal removal. The decision is over the circle, via an integer
  incidence matrix.
- For odd prime $p$, MDS readouts of length $2d-1$ and dimension $d$,
  and a homogeneous quadratic phase, either local quadratic removal
  works or the $k$-copy amplitude under local contractions is at most
  $p^{-k/4}$. Every phase in this family is spectrally invisible.
  A ten-party example uses the five evaluations of a quadratic over
  $\mathbb F_5$, phased by the square of its linear coefficient.

**Formal scope.** Lean proves the scalar ray implications from
convexity and the fold inequalities, and independently the ten-party
bound for arbitrary block lengths, including the code and auxiliary
coefficient estimates. See [Detection](../../formal/SpectralResidue/Detection.lean),
[FiveAmp](../../formal/SpectralResidue/FiveAmp.lean),
[Distance](../../formal/SpectralResidue/Distance.lean) and
[Catalyst](../../formal/SpectralResidue/Catalyst.lean).
The spectral, general catalytic and general MDS statements are
manuscript arguments. See [external inputs](../dependencies.md),
[abelian and group codes](../group-codes/) and
[quadratic code conversion](../catalytic-codes/).
