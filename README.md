# Entropy and tensors

Research notes and Lean proofs by **AxelHu, with Dot**. These are preprints;
the formal statements and the scope of the checks are listed below.

## A rank test for torsion and the gap between abelian and mixed-linear entropy

[Paper (PDF)](papers/rank-gap/paper.pdf) · [LaTeX source](papers/rank-gap/paper.tex) · [Lean entry point](RankGap.lean)

Take three independent uniform elements `a,b,c` of **Z/4Z**. Give eight
observers the outputs

```
 A      B      C       D       E       F        G          H
 a      b      c      a+b     a+c     b+c     a+b+c    (a-b, 2c)
```

The final pair belongs to **one** observer. These 64 equally likely words give
an abelian entropy vector outside the closed cone of subspace ranks over
all fields. The [38-term inequality](RankGap/Functional.lean) is nonnegative
on every field arrangement, every nonnegative mixture, and every limit of
such mixtures. The table above gives **−1 bit**.

The construction answers the strict-containment question of
[Khazaei, §V](https://arxiv.org/abs/2608.09543). Its systematic code gives
a cyclic-ququart stabilizer state outside the quantum linear rank cone and
the closed cone of prime-dimensional stabilizers, addressing
[Song and Cao, Supplementary Note 11](https://arxiv.org/abs/2610.18905v2).
That state uses eight observed parties plus a purifier, **twelve physical
ququarts** in all. A related consequence concerns the functions of placements
in the Gaussian cut formula for abelian codes.

The general rank test in the paper detects the obstruction
`ker(t) ∩ im(t)` to splitting integer multiplication on a finite-length
object. It separates a prime power from arbitrary mixtures of dimensions of
lower valuation. The paper includes a binary-frame construction with
asymptotically `(4 + o(1)) ln(t) / ln ln(t)` observations. No minimal-party
claim is made.

### What Lean verifies

| Declaration | Statement |
| --- | --- |
| [`field_nonneg`](RankGap/Functional.lean) | Universal expanded inequality for finite-dimensional subspaces over division rings. |
| [`witness_gap`](RankGap/Witness.lean) | Exact value −1 on the specified additive maps, via kernel-size computations. |
| [`separation`](RankGap/Cone.lean) | Exclusion from the closed cone of nonnegative mixtures, even across division rings. |
| [`abelian_separation`](RankGap/Abelian.lean) | The separating profile comes from subgroup indices in an abelian group of order 64. |
| [`balanced_field_nonneg`, `balanced_witness_gap`](RankGap/Balancing.lean) | Balancing preserves field validity and the violation. |

The formal coordinates use logarithms of image sizes or kernel indices.
The categorical generalization, compact frames, tensor and stabilizer
applications are proved in the paper, **not** part of the Lean claims.
The Lean proof of the small example does not depend on the Python scripts.

### Reproduction

Install Lean via elan. The toolchain and mathlib revision are pinned
(Lean 4.29.0). From this directory:

```sh
lake exe cache get
lake build RankGap
lake env leanchecker -v RankGap
```

The main theorems were checked with the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
For independent exact arithmetic checks, run with Python 3.10 or newer
(no dependencies):

```sh
python3 tools/check_rank_gap.py
python3 tools/check_frames.py
```

The first script checks every one of the 256 projections. The exceptional
subset is `GH`: its entropy is 4 bits, whereas the corresponding ranks over
the rationals and the binary field sum to 5. That discrepancy by itself
does not establish separation; the universal inequality is essential.
The second script checks 460 binary frames and 108 prime-power examples.

License: [MIT](LICENSE).
