<!-- 50 convex -->
# All tolerances for one-collapsible complexes

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ToleranceTrees.lean) · [Modules](../../formal/ToleranceTrees/)

For a finite simplicial complex K, its t-tolerance complex consists
of the sets from which deleting at most t labels leaves a face of K.
We prove the **d = 1** case of
[Kim and Lew, Conjecture 1.4](https://arxiv.org/pdf/2109.03030#page=3):
for every t ≥ 0, the t-tolerance complex of a 1-collapsible
complex is **(2t+1)-collapsible**. The bound is sharp for every t.

The argument processes a leaf bag first, then scans the remaining
tree from its neighbour. Each label outside the leaf can enter the
scan only once. This gives a count independent of the number of
branches and works with positive integer deletion costs too.

Kim and Lew obtained the corresponding Leray bound;
[Selvaraja](https://arxiv.org/abs/2611.14384) proved collapsibility
in several ranges and for subtree graphs of spiders. We do not
address d ≥ 2 here.

**Formal scope.** Lean proves the
[upper bound](../../formal/ToleranceTrees/One.lean) from the
definitions and verifies the
[sharpness example](../../formal/ToleranceTrees/Sharp.lean)
for every t. The weighted variant is a manuscript argument.
