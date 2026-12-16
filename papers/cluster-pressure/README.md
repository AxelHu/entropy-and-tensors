<!-- 112 entropy -->
# Clustering, rotations and quasi-Assouad dimension

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Terminal amplification](../triangle-clouds/paper.tex) · [Examples with sparse delays](../delay-spectrum/paper.tex) · [Stationary overlap formula](https://github.com/AxelHu/entropy-and-tensors/tree/7e4a252/papers/real-overlap) · [Lean library](../../formal/ClusterPressure.lean) · [Audit](Audit.lean)

For a self-similar set $K$ work in its affine span, of dimension $d$.
Choose a ball containing its own images. Let $M_n$ be the largest number
of **distinct similarities** of word length $n$ whose images of the ball
have a common point. Exact repetitions count only once. These counts are
submultiplicative.

* If the exponential growth rate of $M_n$ is zero, the quasi-Assouad
  dimension of $K$ is its box dimension.
* Otherwise suppose distinct length-$n$ maps of equal contraction ratio
  are separated by at least $2^{-An}$ in affine coordinates at all large
  lengths. Some nonzero invariant $V$ then gives
  $\dim_{\mathrm{qA}} K\ge\dim V+\dim_{\mathrm B}(\pi_V K)$,
  with $\pi_V$ the projection onto $V^\perp$.
* An irreducible rotation action under this separation hypothesis gives
  full quasi-Assouad dimension in the second case. In the plane with
  algebraic coefficients, the second case gives the minimum of the
  displayed costs over nonzero invariant subspaces, including the whole
  plane.

The lower bound also works on arbitrarily wide multiplicative bands of
lengths admitting rich separated clusters. It uses an average over the
length of the padding before a suffix and a bounded list of words to
recover independent directions. The planar formula also uses the
stationary theorem on line quotients.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the normalized frame update in Section 5 after the perturbation is expressed in the old frame, accumulation of the resulting errors, and termination under a fixed increment and total entropy budget. The geometric and probabilistic estimates supplying these data and both dimension assertions are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build ClusterPressure
lake env leanchecker --fresh ClusterPressure
lake env lean -t0 -DwarningAsError=true papers/cluster-pressure/Audit.lean
~~~
