<!-- 39 descent -->
# A quadratic arity obstruction for a single scalar map

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ArityCost.lean) · [Modules](../../formal/ArityCost/)

A single symmetric multilinear map on a finite abelian p-group
vanishes when each of its k inputs gives zero on the same cyclic
observation of B digits. To express the map as a sum in which each
term factors through a label in one slot, the average label cost can
be at least **k²B/64 digits**. The output itself is cyclic. The labels
may differ from slot to slot and may be chosen after seeing the map.

* For k = 4n with n ≥ 2, take B = 4b with b ≥ kⁿ.
* An integer sieve removes words containing a low-period row exactly
  once. Reading an auxiliary diagonal from opposite directions makes
  one term visible and eliminates all other tests.
* The problem differs from [37](../local-decoder/): no reuse across
  different partners or maps is required. The example does **not**
  resolve the fixed-arity logarithm in [34](../twin-filtration/),
  nor does it give a lower bound for unrestricted bipartitions.

**Formal scope.** Lean proves [the scalar construction and vanishing](../../formal/ArityCost/Package.lean),
[permutation symmetry](../../formal/ArityCost/Symmetry.lean),
[the layer witness](../../formal/ArityCost/Witness.lean),
[the aggregate lower bound](../../formal/ArityCost/Cost.lean) and
[its quadratic specialization](../../formal/ArityCost/Quadratic.lean).
The logarithmic formulation and the deductions for circle-valued maps
are in the manuscript. See [dependencies](../dependencies.md).
