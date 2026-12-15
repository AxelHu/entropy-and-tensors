<!-- 60 convex -->
# Exact ground sets for intersecting set-pair systems with a short side

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ExactTuza.lean) · [Modules](../../formal/ExactTuza/)

Consider finite pairs of sets of sizes a and b, with the first side of
each pair disjoint from its own second side and meeting all others.
How many distinct elements can occur?

For **each fixed b ≥ 2 and all sufficiently large a** the answer to
[Tuza's problem](https://doi.org/10.1016/0095-8956(85)90043-7)
is exact. With $s=\lfloor ab/(b+1)\rfloor$ it is

$$
n(a,b)=\eta(a,b+1)=s+b+(a-s)\binom{s+b}{b}.
$$

Take all b-subsets of one set of size s+b. Pair each with its complement
there, padded by a−s new elements of its own. **Only this construction
attains the maximum** up to relabelling. Its large sides also maximize
the number of vertices in a critical a-uniform hypergraph of transversal
number b+1.

- The sufficient threshold $T_b=(b+1)^{O(b)}$ is explicit in §4.
  This is not the balanced case: Nagy and Patkós improved the construction
  there. [Iarovikova et al.](https://arxiv.org/abs/2611.36499)
  give asymptotics across all ratios.
- Rewarding or penalizing each pair by a real price λ gives the exact
  maximum $\max_{1\le j\le a}\{j+b+(a-j+\lambda)\binom{j+b}{b}\}$
  whenever $a\ge T_b$ and $a+\lambda\ge 3T_b/4$. The proof controls
  missing single exchanges by slack in Bollobás's inequality and gives
  a linear stability window.
- With exactly $\binom{j+b}{b}$ pairs, for **any** $a\ge j\ge T_b$
  the best ground set has $j+b+(a-j)\binom{j+b}{b}$ elements. There is
  also a sharp inequality with no cap on the first sides.
- For a=d+1 and b=k the [Euclidean examples](../extreme-balls/)
  now attain the precise [convex tolerance bound](../tolerance-clocks/).
  This determines the maximal k-optimized smallest enclosing ball basis,
  tolerant Helly number for congruent balls, and the largest collapse and
  Leray numbers after tolerance of convex nerves in this range.

**Lean scope.** [Tuza](../../formal/ExactTuza/Tuza.lean) proves both
unweighted numbers. [Optimum](../../formal/ExactTuza/Optimum.lean),
[Critical](../../formal/ExactTuza/Critical.lean) and
[Realization](../../formal/ExactTuza/Realization.lean) cover signed
prices, equality, stability and attainment. [Fixed](../../formal/ExactTuza/Fixed.lean)
and [OneSide](../../formal/ExactTuza/OneSide.lean) give the prescribed
binomial counts and the one-sided inequalities. [Geometry](../../formal/ExactTuza/Geometry.lean)
combines the finite results with the geometric construction, monotone
bound and collapse theorem. The growth notation, LP-type interpretation,
homology and literature discussion are in the manuscript.
