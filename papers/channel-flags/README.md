<!-- 125 tensors -->
# Prefix rigidity from partial multiplication tests

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ChannelFlags.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Suppose a bilinear map admits linear readouts that multiply linear
coordinates of the two inputs in division rings. Each readout may lose
information. We ask only that **each pair of nonzero inputs** is
detected by some readout.

Grow two input flags one dimension at a time through size $N$. Let
$d(k)$ denote the dimension of the span of all outputs at size $k$.

* At some common prefix, $d(k)\ge\max(N,2k-2)$.
* A whole interval of small costs has to be paid for in advance:
  if $d(k)<2k-2$ for $a<k\le b$, then $d(a)\ge b$. This gives the same
  sharp logarithmic distribution as for [one division-ring multiplication](../product-flags/),
  even though its jump inequality can fail here.
* For $0\le r\le2$, $t\ge0$, a bilinear map costing at most $rk+t$ at
  every prefix is at slice-rank distance at least $(1-r/2)N-r-t$
  from every map with these readouts.

This limits one route to dense Sidon graphs. The readout hypothesis
is stronger than nonsingularity; the paper includes a separating example.
There is no general upper bound here on integer Sidon sequences.

## Verification

[Statement.lean](Statement.lean) gives five statements in Mathlib notation.
`ChannelFlagTests.interval` and `.distribution` treat arbitrary infinite
flags. `.peak`, `.distance` and `.slice_distance` require only a finite
prefix. The slice bound is checked in its equivalent subspace formulation:
on intersecting the two terminal inputs with arbitrary subspaces, charge
the dimension of the remaining error span plus the two input codimensions.
The conversion to slices, examples and Sidon discussion are paper arguments.

```sh
lake build ChannelFlags
lake env lean -t0 -DwarningAsError=true papers/channel-flags/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/channel-flags/Audit.lean
lake env leanchecker --fresh -v ChannelFlags
```

All 15 modules and all 15 dependencies from `ProductFlags` passed a
clean build and individual kernel replay. The audit covers 297 local
declarations, including 229 proof constants, with only the three standard
Lean axioms. Of these, 155 declarations and 110 proof constants are new here.
