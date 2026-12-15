<!-- 54 convex -->
# Five labels suffice for one deletion in a two-collapsible complex

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/TolerancePairs.lean) · [Modules](../../formal/TolerancePairs/)

We prove the **d = 2, t = 1** case of
[Kim and Lew's Conjecture 1.4](https://arxiv.org/pdf/2109.03030#page=3).
Allowing one deletion in a 2-collapsible complex gives a
**5-collapsible** complex. One may restrict the deletion to any
specified set of labels. Even with only two authorized labels,
four does not suffice.

Kim and Lew obtained 5-Lerayness. The extra step here is to lift
each elementary collapse. Fix an outside label. The alternatives
for deleting an old label give two clique complexes glued along a
clique. In their complement, a simplicial label and its first
non-neighbour suffice. Including the original free pair and the
outside label costs at most five.

**Formal scope.** Lean proves the [two upper bounds](../../formal/TolerancePairs/Pairs.lean)
and [sharpness](../../formal/TolerancePairs/Sharp.lean), including
the [outside-link argument](../../formal/TolerancePairs/Exact.lean)
and [separator lemma](../../formal/TolerancePairs/Separator.lean).
It uses the elementary definitions and interval-removal tools in
[ToleranceTrees](../../formal/ToleranceTrees/). This is not a proof
for arbitrary d and t.
