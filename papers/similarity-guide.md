# Exact overlaps and full slices: a guide to the proofs

[Hochman's question, p. 6](https://arxiv.org/pdf/1503.09043#page=6) · [Strongest set statement in Lean](fixed-slices/Statement.lean) · [Measure statement in Lean](similarity-dimension/Statement.lean) · [All papers](README.md)

**One fixed direction suffices.** Suppose a finite affinely irreducible
system of contracting similarities has a dimension drop but no exact
overlaps. Then its attractor contains a compact subset of the same
Hausdorff dimension, **every** nonempty slice of which in one
nontrivial invariant direction has full dimension. This gives both
Conjecture 1.3 and the stronger possibility suggested just below it.

For the shortest route to the original conjecture, start with
[Full slices from exact quotient entropy](similarity-slices/paper.pdf).
For the full-dimensional family of slices, go directly to
[One invariant direction and a compact core of full slices](fixed-slices/paper.pdf).
Both use the [finite-word dimension formula](similarity-dimension/paper.pdf).

## Precise statement

Write $f_a(x)=b_a+r_a U_a x$ on $\mathbb R^d$, where $0<r_a<1$ and
$U_a$ is orthogonal. Affine irreducibility means that no nonempty
proper affine subspace is mapped into itself by every $f_a$. Let $X$
be the nonempty compact attractor, $D=\dim_H X$, and $\sum_a r_a^s=1$.

At least one of the following holds:

1. $D=\min(d,s)$.
2. Two distinct words of the same positive length give exactly the same map.
3. There is a subspace $V$ with $U_aV=V$ for all $a$ and $0<k=\dim V<d$,
   and a compact $F\subseteq X$ with $\dim_H F=D$, such that

$$
\dim_H\bigl(F\cap(x+V)\bigr)=k\quad\text{for every }x\in F.
$$

In the third alternative one can also require
$\dim_H\pi_V F=\dim_H\pi_V G=D-k$, where $\pi_V$ projects onto
$V^\perp$ and $G$ consists of all $x\in X$ with
$\dim_H(X\cap(x+V))=k$. This concerns the projection of the **good
points**, not necessarily that of all of $X$. Full dimension does not
imply positive volume.

## How the arguments fit together

**Measure formula.** For any strictly positive probability vector $p$, let
$\mu$ be the self-similar probability, $\chi=-\sum_a p_a\log r_a$, and
$W_n$ an independent $n$-letter word with this law. For each invariant
$V$ let $h_V$ be the limiting Shannon entropy per letter of the induced
map $f_{W_n}^V$ on the quotient by $V$. Labels agree precisely when
$f_u(z)-f_v(z)\in V$ for **all** $z$, not just at the origin. Then
$\mu$ is exact dimensional and

$$
\dim_H\mu=\min_{V\text{ invariant}}\left(\dim V+h_V/\chi\right).
$$

The [finite-word proof](similarity-dimension/) includes attainment.
No separation, algebraicity or bound on the entropy of rotation products
is assumed.

**From a measure to a slice.** With $p_a=r_a^s$ and no exact overlaps,
the zero subspace gives $s$ in the minimum and the whole space gives
$d$. Since $\dim_H\mu\le D$, a strict drop forces a nontrivial
minimizer. [The slice bound](similarity-slices/) gives, for each fixed
invariant $V$, at $\mu$-almost every $x$,

$$
\dim_H(X\cap(x+V))\ge\dim_H\mu-h_V/\chi.
$$

For a minimizer the right side is $\dim V$.

**Why the stronger conclusion takes more work.** The preceding law
may have dimension strictly below $D$. Merely approximating $D$ by
other laws could change the direction at every stage. The
[compact-set proof](fixed-slices/) first compares projected grid
entropies of long blocks to select one common direction. Only then
does it use exact quotient maps to group separated cylinders and
construct $F$.

## Checking the formal claims

The [measure](similarity-dimension/Statement.lean),
[original trichotomy and slice bound](similarity-slices/Statement.lean)
and [stronger trichotomy](fixed-slices/Statement.lean) have end-to-end
Lean proofs. Each linked file restates the claims in standard Mathlib
terms. From the repository root with the pinned toolchain:

```sh
lake exe cache get
lake build FixedSlices
for dir in similarity-dimension similarity-slices fixed-slices; do
  lake env lean -t0 -DwarningAsError=true "papers/$dir/Statement.lean" || exit 1
done
lake env lean -t0 -DwarningAsError=true papers/fixed-slices/Audit.lean
lake env leanchecker --fresh -v FixedSlices
```

The [audit](fixed-slices/Audit.lean) covers the combined local proof
dependencies. The [earlier analytic proof](similarity-overlap/paper.pdf)
is an alternative exposition with [partially formalized arguments](similarity-overlap/);
it is **not** an assumed theorem in the formal proof.

These manuscripts are preprints by AxelHu with Dot, an AI assistant.
The machine checks concern the formal statements, not peer review of
the manuscripts.
