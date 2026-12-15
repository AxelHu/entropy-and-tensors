<!-- 56 convex -->
# Interval clocks and convex tolerance in all dimensions

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ToleranceClocks.lean) · [Modules](../../formal/ToleranceClocks/)

For **all dimensions d and all tolerances t**, the nerve of a
finite family of convex sets in real d-space becomes
**(η(d + 1, t + 1) − 1)-collapsible** after allowing t deletions.
Here η is the Erdős–Gallai number. This proves the geometric case
of [Kim and Lew's Conjecture 1.4](https://arxiv.org/pdf/2109.03030#page=3),
not the conjecture for arbitrary d-collapsible inputs. We allow
nonnegative integer deletion costs and total budget t.

The proof uses a monotone score on *all* subfamilies with Boolean
intervals as fibres. After deletion, greedily selected scores
give a critical hypergraph of old bases. A single short edge saves
one label in the new basis bound.

**Colourful consequence.** Put h = η(d + 1, t + 1). Suppose every
subfamily of at most h sets of pairwise distinct colours admits
a point missing sets of total cost at most t. Discard at most
h − 1 colours. All remaining sets together then admit one such
point, with **one shared budget**. For six colours in the plane
and one deletion, this gives the direct proof suggested after
[Corollary 6.6](https://arxiv.org/pdf/2109.03030#page=15).

**Formal scope.** Lean proves the [convex presentation and collapse](../../formal/ToleranceClocks/Euclidean.lean),
[abstract transfer](../../formal/ToleranceClocks/Transfer.lean),
[weighted transfer](../../formal/ToleranceClocks/Weights.lean),
[matroidal lemma](../../formal/ToleranceClocks/Neighbours.lean) and
[colourful theorem](../../formal/ToleranceClocks/Colourful.lean).
It uses the definitions in [ToleranceTrees](../../formal/ToleranceTrees/).
The LP-type interpretation and literature comparisons are in the paper.
