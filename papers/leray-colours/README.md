<!-- 52 convex -->
# One deletion in a Leray complex

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/LerayColours.lean) · [Modules](../../formal/LerayColours/)

We prove the **t = 1** case of
[Kim and Lew's Conjecture 1.3](https://arxiv.org/pdf/2109.03030#page=3)
for every d, over every field. If K is d-Leray, allowing one deletion
gives a complex of Leray number at most **⌊(d+3)²/4⌋ − 1**. This is
sharp. No collapsibility assumption is needed.

The proof replicates r marked labels in r rows while keeping all
other labels shared. Every one of the r² cells must be occupied in
the part of interest. Restriction to this part is surjective on
cohomology: first require every off-diagonal cell, then pair the
remaining unwanted configurations by a free diagonal cell.

* For a nonface T of size r, the intersection of the links of
  T minus each of its labels has Leray number at most **r(d+1−r)**
  when nonvoid. This answers
  [Selvaraja's Question 6.2](https://arxiv.org/abs/2611.14384) sharply.
* For d ≥ 1 with deletion allowed only in a specified set of m ≥ 2
  labels, the exact worst bound is the maximum of r(d+3−r) − 1
  over 1 ≤ r ≤ m. It is d for m ≤ 1.
* The paper also gives consequences for squarefree symbolic squares
  and colourful Helly with one deletion. It does not settle the
  conjecture for larger tolerances or its collapsibility analogue.

**Formal scope.** Lean proves the
[main theorem](../../formal/LerayColours/Statement.lean) and
[sharpness](../../formal/LerayColours/Sharp.lean)
from augmented cochains, as well as the
[link bound](../../formal/LerayColours/Question.lean),
[restricted upper bounds](../../formal/LerayColours/Restricted.lean)
and [central examples](../../formal/LerayColours/Centre.lean).
Sharpness for links, optimization and padding for the restricted
formula, and the two applications are manuscript arguments.
