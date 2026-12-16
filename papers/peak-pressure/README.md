<!-- 99 entropy -->
# Box dimension in the plane under the open set condition

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PeakPressure.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

For any finite family of invertible planar affine contractions satisfying
the **ordinary open set condition**, lower and upper box dimensions agree.
The open set need not meet the attractor. If the attractor is not contained
in a line, an address sampled with positive Bernoulli weights can almost
surely be read from the image point. This is a statement about conditional
probabilities, not the absence of every alternative address.

The main case has a common invariant line but no second one, with
nonconstant projection across that line. In lower triangular coordinates
write $a_i,b_i$ for the diagonal entries, $d$ for the horizontal image
dimension. Letter costs are $A_i=-\log_2|a_i|$ and $B_i=-\log_2|b_i|$.
Add the costs along a word. The decisive cut maximizes $A_v+B_z$ over
splits $w=vz$. Before and after the cut two different pressure tests apply.
The answer is the larger of the two roots in Corollary 1.3; the order of
the two contractions can change from letter to letter.

Even without separation the two tests give a bound on covering numbers
with at most **one logarithm** in inverse radius. It disappears when
one test is strict. Two strongly separated maps show that it is necessary
in general. In that example, critical Hausdorff measure is infinite but
sigma-finite and critical packing measure is not sigma-finite.

## What is checked

* [Ordered SOSC statement](Statement.lean): all $0<|b_i|\le |a_i|<1$,
  with the feasible open set meeting the bounded invariant set. The Lean
  proof derives existence of both box dimensions and the unique root
  $\sum_i |a_i|^d |b_i|^{s-d}=1$. It permits arbitrary shears, signs and
  overlap in the projection. Both dimensions are stated as upper and lower
  packing inequalities at **all sufficiently small real scales**.
* [Formula](../../formal/PeakPressure/Formula.lean) also handles mixed
  orders under SOSC subject to the strict opposite-drift
  [lower bound](../../formal/PeakPressure/Bridge.lean).
  [Uniform](../../formal/PeakPressure/Uniform.lean) proves the projection
  estimate and variational upper bound without separation.
  [Fine](../../formal/PeakPressure/Fine.lean) gives the one-log bound
  with explicit finite parameters and a horizontal covering constant.
* The other direction of drift uses the set assertion of
  [Bárány, Hochman and Rapaport, Proposition 6.6](https://arxiv.org/pdf/1712.07353#page=37).
  The passage to ordinary OSC uses exact dimensionality, the real-line
  exact-overlap theorem, entropy growth and a transverse intersection
  estimate. These arguments, the other classes of linear parts and the
  examples are **not** included as Lean proofs.

Run from the repository root:

```sh
lake build PeakPressure
lake env lean -t0 -DwarningAsError=true papers/peak-pressure/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/peak-pressure/Audit.lean
lake env leanchecker --fresh -v PeakPressure
```
