<!-- 80 entropy -->
# Delayed choices and affine images of self-similar sets

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/AffineEmbeddings.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

**Affine embedding conjecture, with strong separation of the target.**
Let $X$ and $Y$ be compact self-similar sets in finite-dimensional
real normed spaces. Suppose the first-level pieces of $Y$ are
pairwise disjoint. If an affine map sends $X$ into $Y$ and its
image on $X$ is not a singleton, then for every generating ratio
$\alpha_i$ of $X$ there is a positive integer $n$ and a nonempty
word $v$ of the target system with

$$
\alpha_i^n=\prod_{j\text{ in }v}\beta_j .
$$

Equivalently, $\log\alpha_i$ is a **nonnegative rational combination**
of the target log ratios $\log\beta_j$. The target word may repeat
letters. There is no separation hypothesis on $X$, injectivity
hypothesis on the affine map or restriction on the arithmetic of
the ratios or the isometry groups.

This gives [Algom–Hochman–Wu, Conjecture 1.1](https://arxiv.org/pdf/2410.19648#page=2)
on the real line, and the strong-separation target case of
[Feng–Huang–Rao, Conjecture 1.2](https://arxiv.org/pdf/1406.5318#page=3).
It does **not** settle that conjecture for all totally disconnected targets.
The paper also notes an intersection consequence of the latter
authors’ Theorem 1.1. That external result and its application
are outside the Lean proof.

## Where the proof lives

The main result is proved end to end in Lean. [Statement.lean](Statement.lean)
states the theorem without project-specific definitions, including
the two attractor equations, the separation condition, the nonconstant
affine restriction and both arithmetic conclusions.

- [Normalization](../../formal/AffineEmbeddings/Normalize.lean) rescales
  affine images after a prefix. The [operator norm on the source span](../../formal/AffineEmbeddings/Support.lean)
  may be positive even when the map is singular.
- [Incompatible affine returns](../../formal/AffineEmbeddings/Flat.lean)
  and [rare tests](../../formal/AffineEmbeddings/Separation.lean)
  force the renormalized map to distinguish emitted words at some
  finite precision. [Multiplicity](../../formal/AffineEmbeddings/Multiplicity.lean)
  bounds the cost of forgetting the input words themselves.
- [Short probes](../../formal/AffineEmbeddings/Guard.lean) and a
  [sum over delays](../../formal/AffineEmbeddings/Slide.lean)
  convert the resulting information into changes visible at a
  common observation time.
- [Initial choices](../../formal/AffineEmbeddings/Sweep.lean) and
  [simultaneous substitutions](../../formal/AffineEmbeddings/Transfer.lean)
  use the same translation capacity. A
  [sumset estimate](../additive-growth/README.md) and the
  [rate contradiction](../../formal/AffineEmbeddings/Rigidity.lean)
  force an exact ratio match for a binary homogeneous subsystem.
- [Binary subsystems](../../formal/AffineEmbeddings/Block.lean),
  [rational cone closure](../../formal/AffineEmbeddings/Cone.lean)
  and [the final deduction](../../formal/AffineEmbeddings/Embedding.lean)
  give the assertion for every original generator.

## Reproduce the checks

With the repository toolchain and pinned dependencies:

```sh
lake exe cache get
lake build AffineEmbeddings
lake env lean -t0 -DwarningAsError=true papers/affine-embeddings/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/affine-embeddings/Audit.lean
lake env leanchecker --fresh -v AffineEmbeddings
```

The standalone audit checks every declaration, including private
ones, in all 88 local modules (65 here, 23 in AdditiveGrowth).
It rejects unsafe declarations, local axioms and transitive
dependencies on axioms outside `propext`, `Classical.choice` and
`Quot.sound`. It also prints the axiom reports for 22 entry points.
Neither the statement file nor the audit is an import of the proof.
