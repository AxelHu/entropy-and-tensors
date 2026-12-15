<!-- 47 laws -->
# A stopped exterior sieve for random alternating tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ExteriorSieve.lean) · [Modules](../../formal/ExteriorSieve/)

For a uniform alternating map from the k-th exterior power of
an n-dimensional space over F_q to F_q^m, let Z be the whole set
of r-planes on which it vanishes. At resonance, m·binom(r,k)=r(n−r),
an independent set B with the same one-site probabilities already
approximates Z by [Methawisal's Theorem 1.1](https://arxiv.org/abs/2609.14340).

**What is the leading error?** A rare neighbouring pair of null planes
brings with it a pencil of s planes. Usually s=q+1. For one alternating
trilinear form, s=q²+q+1 instead. If δ is the expected number of
ordered neighbouring pairs, the first correction to the law of B,
in total variation, is δ/(s(s−1)) times

    law(B with a uniform pencil forced)
    − s law(B with a uniform site forced)
    + (s−1) law(B).

Corollary 1.2 gives the leading constants for the set, Poisson process,
and count. All three distances have negative base-q logarithm
(k−1)n − kr + O(1). This answers [Conjecture 8.3](https://arxiv.org/pdf/2609.14340#page=27).
We fix q and k≥3 and allow m≥1 to vary. This is not a bound on
high factorial moments, or a result for k=2.

**Method.** Stop inclusion-exclusion when freeness fails in degree
k−1, one below the equations. The first exit has an explicit cost.
For the leading term, allow a harmless pair overlap of dimension
k−1 by merging its two members. Under the law seen from a neighbouring
pair the exterior of the pencil has an independent background to
vanishing total-variation error.

**Lean.** [Rate](../../formal/ExteriorSieve/Rate.lean) proves
`eventual_upper` for fixed q,k,m, uniformly for tests bounded by
one on the full set, starting with a uniform linear map. With
h=k−3 **in Lean**, the test discrepancy is bounded by
q^(-(h+2)n + (debit(h,m)+2)r) eventually. The paper instead
uses h=k−1. A kernel of codimension r represents an r-plane in
the dual. The [finite bound](../../formal/ExteriorSieve/FiniteBound.lean)
records all intermediate hypotheses.

The [merger rank estimate](../../formal/ExteriorSieve/Merger.lean)
and [signed cluster identity](../../formal/ExteriorSieve/Cluster.lean)
are also proved. The asymptotic expansion, varying-m interpretation,
Poisson comparison and leading constants are manuscript arguments.
