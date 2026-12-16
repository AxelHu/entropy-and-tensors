<!-- 101 entropy -->
# An arithmetic threshold for full Assouad spectrum

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ArithmeticCloud.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

In every dimension $d\ge3$ we give **three** similarities of any common
ratio $0<t<1/3$. The semigroup is free. The Hausdorff and box dimensions
are $D=\log 3/\log(1/t)$, which can be arbitrarily small, yet the
quasi-Assouad dimension is $d$. With $u=\log_2(1/t)$ and
$A=u(d-1)^2(1+u(d-2))$, the Assouad spectrum is at least

$$D+(d-D)\min\{1,\,1/(A(1/\theta-1))\}.$$

It is therefore **exactly $d$ for $A/(1+A)\le\theta<1$**. This is a
sufficient threshold, not a claim of sharpness.

Two maps fix the origin. Long products of their rotations spread a
given vector over many small patches of a sphere. One use of the third
map shifts the centre. Repeating the construction takes the local
dimension from two to three and then adds one dimension per rotation
block. We count close pairs rather than asking that every patch be hit,
so no spectral gap or equidistribution theorem is needed. The identification
of $D$, as opposed to the elementary upper bound on box dimension, uses
[Hochman](https://arxiv.org/abs/1503.09043).

## What is checked

* [Statement](Statement.lean) spells out the two integral matrices and
  the weighted distance. It derives both close-pair counts for every
  subfamily of fixed-length words and every nonnegative rational squared
  radius, with subexponential losses. It also checks the supply of
  balanced words.
* [Lifting](../../formal/ArithmeticCloud/Lifting.lean) proves the packet
  inequality, including selection of separated output points in any
  pseudometric space. It converts an aggregate collision bound into a
  bound on how many rotations can land in small packets.
* Construction in arbitrary dimension, the geometry of thin shells,
  and the dimension conclusions are **paper proofs**. The Lean library
  verifies the arithmetic and finite selection estimates, not the whole
  dimension theorem.

Run from the repository root:

```sh
lake build ArithmeticCloud
lake env lean -t0 -DwarningAsError=true papers/arithmetic-cloud/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/arithmetic-cloud/Audit.lean
lake env leanchecker --fresh -v ArithmeticCloud
```
