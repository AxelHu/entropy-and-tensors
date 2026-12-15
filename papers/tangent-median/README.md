<!-- 79 tensors -->
# Odd formats and heights over a spectral segment

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/TangentMedian.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

For tensors of order $2m+1$ over any field, how far can the worst
asymptotic rank exponent exceed the flattening exponent $m$?
**The difference is of order $1/m$.** This answers the asymptotic-order
part of [Zhou, Problem 8.3](https://arxiv.org/pdf/2611.38525v3#page=148).
It does not determine the best leading constant or the exact value for
order three.

For equal local dimensions $n\ge2$, take the supremum of
$\log_n\widetilde{\mathrm R}(T)$ over $n$ and nonzero tensors in that
format. Zhou's lower bound and our upper bound give

$$
m+\frac1{8m}
<\frac{m^2}{\sqrt{m^2-1/4}}
\le \sigma_{2m+1}(F)
\le m+\frac{9}{2(2m+1)}.
$$

The paper improves the asymptotic upper bound on
$m(\sigma_{2m+1}(F)-m)$ to $5/16+o(1)$. Earlier numerical bounds
remain preferable in small orders.

Two more consequences of the same height estimate:

- For an arbitrary format, normalize its log dimensions to sum to one
  and let $\delta$ be the distance to $1/2$ of their nearest subset sum.
  The excess over the largest format flattening, in units of total
  log dimension, is at most $18\delta^2$. The power is optimal.
- For a fixed nonzero tensor with largest flattening rank $M$, tensor
  in a matrix of rank $q$ on **two new sites**. The log asymptotic rank
  exceeds $\log(qM)$ by at most $(\sum_i\log r_i)^2/(2\log(qM))$,
  where $r_i$ are the one-site ranks. The triangle of rank-two wires
  gives a matching order of $1/\log q$.

## Proof and verification

Test a third point in the tangent cone at regular points along a
spectral segment of length $1-\eta$. The two endpoint directions and
the third direction lie in a Euclidean half-plane. Its triangle has
perimeter at most two. Taking limits from both sides bounds the actual
height by $\sqrt{2\eta}$ even at a nonsmooth foot. For a diametral
segment the same test gives stronger one-sided bounds. A weighted
median of the feet then yields the quadratic estimate.

- [Rail](../../formal/TangentMedian/Rail.lean),
  [Ellipse](../../formal/TangentMedian/Ellipse.lean) and
  [Height](../../formal/TangentMedian/Height.lean):
  the real-variable tests, projection height and one-sided bounds.
- [Median](../../formal/TangentMedian/Median.lean),
  [Window](../../formal/TangentMedian/Window.lean),
  [Format](../../formal/TangentMedian/Format.lean) and
  [Odd](../../formal/TangentMedian/Odd.lean):
  median, barycenter arithmetic, quadratic defect and explicit odd bound.
- [Accessory](../../formal/TangentMedian/Accessory.lean):
  the matrix bound from a tensor-train price inequality.

The [standalone statement](Statement.lean) spells out the hypotheses
of the explicit odd bound in real-variable notation. **This is not
an end-to-end tensor formalization.** The spectral inputs, including
the tangent test, are justified in the paper using the
[listed dependencies](../dependencies.md). The tensor interpretations,
lower bounds and improved asymptotic constants are also on paper.
The library has nine modules and uses only the three standard axioms.

From the repository root:

```sh
lake build TangentMedian
lake env lean -t0 -DwarningAsError=true papers/tangent-median/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/tangent-median/Audit.lean
lake env leanchecker -v TangentMedian
lake env leanchecker --fresh -v TangentMedian
```
