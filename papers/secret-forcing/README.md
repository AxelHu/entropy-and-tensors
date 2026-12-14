<!-- 04 entropy -->
# Forcing entropy profiles by perfect secret sharing

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SecretForcing.lean) · [Modules](../../formal/SecretForcing/) · [Finite checks](../../tools/check_secret.py) · [Nonabelian example](../../tools/check_six_cross.py)

Keeping the same access structure, can a mixed-linear scheme always
match the individual share costs of an abelian scheme? Can abelian
schemes always match homomorphic schemes? **No to both.** These are
the two questions in [Jafari and Khazaei, Problem 6.4 (ePrint)](https://eprint.iacr.org/2019/575).
This also answers the fixed-access question in
[Khazaei, §V](https://arxiv.org/abs/2608.09543).

Two reductions explain why. Access decisions and individual upper
bounds can force the **entire** entropy profile of specified normal
quotients of a finite p-group. A tournament of auxiliary shares then
turns many individual bounds into a single maximum. With a one-bit secret:

- 30 participants suffice for a contribution-vector separation of
  abelian from mixed-linear schemes. For 53 participants the maximum
  information ratio can be 2 for an abelian scheme, versus **at least
  2 + 1/3750** for mixed-linear schemes.
- Applying the same reductions to Khazaei's 16-variable example gives
  strict homomorphic advantages over abelian schemes for both criteria.
  The bounds on the numbers of participants are 1,376 and 34,012
  respectively, not claimed minimal.

## What Lean verifies

Names below are in the `SecretForcing` namespace.

| Declarations | Statement |
| --- | --- |
| [`Tower.force`](../../formal/SecretForcing/Tower.lean), [`Tower.joint`](../../formal/SecretForcing/Transfer.lean) | Conditional increments from access and caps, with quantitative error bounds. |
| [`Group.realizes`, `Group.profile`, `Group.transfer`, `Group.rigid`](../../formal/SecretForcing/Normal.lean) | Normal kernels on a finite p-group times a prime-order dealer, and the forcing theorem on arbitrary lists of normal quotients. |
| [`contribution_gap`, `Amp.separation53`](../../formal/SecretForcing/Result.lean) | The two explicit gaps against the closed cone of mixtures over division rings, including the finite access and cost checks for the one-bit construction. |
| [`SixCross.containment`](../../formal/SecretForcing/SixCross.lean), [`SixCross.sixteen_entropy`](../../formal/SecretForcing/SixCrossLift.lean) | Six-cross containment and its sixteen-variable inequality in the finite abelian coset model. |
| [`SixCross.closed`, `SixCross.obstruction`](../../formal/SecretForcing/SixCrossCone.lean) | Extension to the closed abelian cone and the lower bound 1/70 on uniform distance to a profile with gap −1. |

The group statements use kernel indices, with the same elementary
uniform-coset interpretation as in [the group-code paper](../group-codes/). The general tournament beyond the
three-cycle, removal of unused nodes, the nonnormal variant and the nonabelian witness
are manuscript steps. The separate Python check reconstructs the order-2⁴³
group, its normal subgroups and its index-two violation. It is not a
kernel proof of that example.
