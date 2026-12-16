<!-- 96 entropy -->
# A planar self-affine set without box dimension

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean](../../formal/OscillatingBox.lean) · [Independent statement](Statement.lean) · [Audit](Audit.lean)

Six invertible affine contractions of the plane have a compact attractor `K` with

$$
1\le \underline{\dim}_{\rm B}K\le 1+\log_2(8/7)<6/5
   <4/3\le\overline{\dim}_{\rm B}K.
$$

The same six planar maps with a third, rapidly contracting coordinate give a **strongly separated** example in three dimensions, with lower box dimension less than 5/4 and upper box dimension at least 4/3. This answers [Banaji's Open Questions 1.4 and 1.5](https://arxiv.org/pdf/2612.11237#page=4) in the negative. Banaji's original examples were in dimensions three and four respectively. The planar example here has overlaps.

## Two scales and one split

Write $r_0=4$, $r_{j+1}=r_j^3$, and $t=\sum_{j\ge0}2^{-r_j}$. For $i,j,u\in\{0,1\}$ take

$$
A_{ij}(x,y)=(x/4,(y+i+tj)/2),\qquad
C_u(x,y)=((x+u)/2,(x+u)/2+2^{-24}(y-x)).
$$

At exponent $3r+4$, where $r=r_j$, the first $r$ binary places of $t$ give an odd numerator. The vertical translations separate, and a diagonal segment in the attractor supplies the remaining points of a packing. At exponent $r^2$ the same parameter is almost rational. To count the resulting coincidences even when the two types of letters are interleaved, split each word where the excess of horizontal over vertical contraction is largest. Before that point one grid captures all the vertical translations from the A-letters. After it the horizontal contraction covers the full choice of labels. The exponent from the shear cancels against the saving at the split.

## Lean scope

The main theorem is proved end to end. The [independent statement](Statement.lean) defines the maps, sparse binary parameter, compact invariant sets, covering numbers, lower and upper limits and nonexistence of the limit directly using Lean and Mathlib. It then checks the theorem after identifying the two recursive definitions of the exponents by induction.

- The external covering number is Mathlib's, with centres unrestricted. The metric is the product maximum metric. The limits use **all positive real radii** approaching zero. The proof shows the counts are nonzero and finite. The theorem also checks bijectivity and squared Euclidean contraction by a factor at most 1/2.
- The two invariant compact sets are proved nonempty and unique. Projection and disjointness of the lifted pieces are explicit. The lift uses the tag order 00, 01, 10, 11, 0, 1 on the four A-letters followed by the two C-letters.
- The proof uses no external dimension theorem. The discussion of earlier work and the standard equivalence of box dimensions between equivalent norms are not formalized.

Proof entry: [Witness](../../formal/OscillatingBox/Witness.lean). The main counting steps are [Packing](../../formal/OscillatingBox/Packing.lean), [Shear](../../formal/OscillatingBox/Shear.lean), [Blocks](../../formal/OscillatingBox/Blocks.lean), [Peak](../../formal/OscillatingBox/Peak.lean), and [Weights](../../formal/OscillatingBox/Weights.lean).

From the repository root:

```sh
lake build OscillatingBox
lake env leanchecker --fresh OscillatingBox
lake env lean -t0 -DwarningAsError=true papers/oscillating-box/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/oscillating-box/Audit.lean
```
