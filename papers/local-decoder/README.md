<!-- 37 descent -->
# The sharp cost of reusable quotients for multilinear maps

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/LocalDecoder.lean) · [Modules](../../formal/LocalDecoder/)

Choose a finite-index subgroup at each abelian group in a family.
How much more information must each quotient carry if it has to work
with **every partner**? Each multilinear map vanishing on the original
box must be expressible as a sum with one descending slot per term.

* A single assignment serves every tuple of bounded arity, all targets,
  and all such maps. At fixed arity cap ≥ 2 the sharp worst-case cost
  for observations of at most b bits is **Θ(b log(2 + b))**.
* The lower bound needs only a bipartite graph, one bilinear map per edge,
  and cyclic observations on finite abelian 2-groups. Conversely, one
  prescribed partner length D costs at most D extra digits on the first
  side in the cyclic setting.
* If the labels must also be invariant under observation-preserving
  automorphisms, a bound fails even at one bit.

This separates reuse from canonical choice. It does **not** show that the
logarithm in [34](../twin-filtration/) is necessary for a single tuple
or for the trilinear denominator problem.

**Formal scope.** Lean proves the [upper bound](../../formal/LocalDecoder/Policy.lean),
the [explicit edge tests](../../formal/LocalDecoder/Mesh.lean),
[aggregate cost and worst-case lower bound](../../formal/LocalDecoder/Budget.lean),
the [fixed partner lemma](../../formal/LocalDecoder/Single.lean) for cyclic
presentations, and the [invariance obstruction](../../formal/LocalDecoder/Shear.lean).
Putting a finite abelian group with cyclic observation in those coordinates
and translating cardinal powers to asymptotic notation are manuscript steps.
See the [dependency notes](../dependencies.md).
