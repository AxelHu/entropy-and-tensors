<!-- 66 entropy -->
# Exact overlaps for nonhomogeneous diagonal measures and products of similarities

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/DiagonalOverlap.lean) · [Modules](../../formal/DiagonalOverlap/)

Consider finitely many maps $x_i\mapsto b_{a,i}+\lambda_{a,i}x_i$
on $\mathbb R^d$ with $0<|\lambda_{a,i}|<1$. At each step a
single independent letter $a$, with fixed positive probabilities,
determines **all** the coordinates. The diagonal linear part may
change with each letter.

If every coordinate has no exact overlaps, and no two coordinates
have the same list of **signed** ratios, the dimension of the
coding measure is its Lyapunov dimension capped at $d$. This removes
the homogeneity hypothesis asked about on
[page 4 of Rapaport's paper](https://arxiv.org/pdf/2612.02048#page=4)
and allows equal Lyapunov exponents as well. It also gives the
capped affinity dimension of the attractor under these hypotheses.

More generally, order the coordinates by increasing
$\chi_i=-\mathbb E\log|\lambda_{a,i}|$. Let $R(J)$ be the
entropy rate of the **exact affine compositions** on coordinates
$J$. When the signed lists are pairwise distinct, put $s_0=0$
and

$$
s_k=\min_{J\subseteq\{1,\dots,k\}}
\left(R(J)+\sum_{\substack{i\le k\\i\notin J}}\chi_i\right).
\qquad
\dim\mu=\sum_{k=1}^d\frac{s_k-s_{k-1}}{\chi_k}.
$$

Theorem 1.2 covers identical signed lists too: minimize over
invariant product subspaces instead of coordinate subsets. It
works for simultaneous products of real similarities, assuming
the random linear products have entropy $o(n)$ at length $n$.
This condition is automatic for diagonal maps. These are almost
sure local dimension results, not assertions of absolute
continuity.

The proof follows old blocks of the random history backwards.
It controls their unresolved variance along **every** possible
path of scales, rather than comparing an eccentric rectangle to
a cube. A disjoint sample of these blocks provides a perturbation
at the present scale. The argument combines the threshold method of
[Kittle and Kogler](https://arxiv.org/abs/2610.10511) with ideas
from our [p-adic](../padic-overlap/) and [real](../real-overlap/) arguments.

## What Lean proves

**Theorem 1.1 now has an end-to-end Lean proof** in the companion
[finite-scale paper](../diagonal-dimension/), using a different
argument. See its [standalone statement](../diagonal-dimension/Statement.lean)
for the nonhomogeneous measure corollary, or
[Diagonal.lean](../../formal/DiagonalDimension/Diagonal.lean)
for the formula allowing exact overlaps. The more general
**Theorem 1.2 remains a manuscript result**.

The list below describes this paper's original
`DiagonalOverlap` library, not the later `DiagonalDimension`
library. No theorem here assumes either dimension formula as an
axiom.

- In §1, [Diagonal](../../formal/DiagonalOverlap/Diagonal.lean)
  proves the invariant-coordinate lemma for separated lists over any
  field.
- In §2, `exact_cut` in [Saturation](../../formal/DiagonalOverlap/Saturation.lean)
  is an abstract lattice theorem. Under modularity of the prices,
  submodularity of the information, the bounds in §2 and an explicit
  extension hypothesis, it proves the minimum formula. The extension
  hypothesis says that a strict gap to the exact rate in an invariant
  saturated quotient gives a strictly larger saturated space.
  Its proof for the coding is in the manuscript.
- In §5, [PacketBridge](../../formal/DiagonalOverlap/PacketBridge.lean)
  proves the finite probability estimate and the disjoint packet
  certificate. [Observation](../../formal/DiagonalOverlap/Observation.lean)
  proves the selection decision is unchanged if any untested values
  are replaced.
  [Conditioning](../../formal/DiagonalOverlap/Conditioning.lean)
  proves the conditional factorization for an independent product
  of finite blocks. First report the linear labels, then a cell per
  block whose grid may depend on the **whole** linear report. Select
  from these data and reveal discarded blocks. Under this observation
  the retained blocks still have their own conditional laws.
  Identifying the data and covariances of the actual affine coding
  with these finite objects is a manuscript step.

### Finite statement in §5

Use a product of finite laws, allowing different laws at different
times. In band $i$ with block length $n_i>0$ and absolute start $a_i$,
a candidate of relative age $j$ uses the window
$[a_i+j,a_i+j+n_i)$, with independent shifts included among the
coordinates. Its score $0\le Z_{ij}\le d$ may use all coordinates
before the window's end. For **each** history, sum the expected scores
computed by refreshing each candidate's own window independently,
one at a time. Assume that sum is in $[cn_i/2,Cn_i]$ in each band,
where $c,C>0$. These bounds are premises of the original sampler. The companion
[variance argument](../../formal/DiagonalDimension/Credit.lean)
discharges them in the signed diagonal setting.

The code proves that choosing one random parity of chunks and one
uniform offset in each retained chunk gives a score of mean at least
$c/4$ and second moment at most $D=dC/2+2C^2$. It does not impose
independence between different bands' scores. Suppose each tested
weight satisfies $rZ_{ij}\le v_{ij}\le1$ with $r\ge0$, and the
number $M$ of bands satisfies $rMc/8\ge1$. Then:

- `observed_probability` proves a success probability of at least
  $(c/4)^2/(4D)$ on the common history with its sampling choices.
- `observed_certificate` proves that on success, when the complete
  band ranges are disjoint, the algorithm retains disjoint windows
  of total weight in $[1,2]$.
- [BitExample](../../formal/DiagonalOverlap/BitExample.lean) supplies
  a nonconstant fair-bit example with all premises proved for
  $M\ge8$ and bound $1/160$.

The analytic ingredients, including the rectangular energy
estimate in §4, rotation averaging, convergence in distribution,
the entropy limits, and Feng and Hu's dimension formula, are
not formalized here. The scalar threshold integral has a
[separate formal proof](../../formal/RealOverlap/TestArea.lean).

### Reproduce the checks

From the repository root with its pinned toolchain and dependencies:

```sh
lake exe cache get
lake build DiagonalOverlap
lake env lean -t0 -DwarningAsError=true papers/diagonal-overlap/Audit.lean
lake env leanchecker --fresh -v DiagonalOverlap
```

The standalone [audit](Audit.lean) checks the transitive axioms of
every declaration in the local import closure, including private
helpers. It allows only `propext`, `Classical.choice` and `Quot.sound`.
It also prints the individual axiom reports for selected entry points.
The last command replays the target with its imported declarations
in a fresh Lean kernel; this is not a second proof assistant and
does not check any manuscript-only claim.
