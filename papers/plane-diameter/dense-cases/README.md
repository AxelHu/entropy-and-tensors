# Dense upper-bound comparisons

These generators and proposed integer weights reproduce the two dense
Finch certificates, without checking in either square matrix of proposed
integer distances. The exporters and Python generators are **untrusted
proposal generators**. The Lean grid slices check exact rational grid
coordinates; the distance row slices use `decide +kernel` to verify
every square-root entry by two integer comparisons and check the weighted
row sum. The final Lean file verifies the original `upperCheck`, not a
weaker test and not a native evaluator assertion. The final fee is
proved equal to an exact list dot product so that the kernel does not
repeatedly index a large reconstructed array.

From the repository root with the pinned Lean toolchain:

~~~sh
lake build PlaneDiameter
export FINCH_SHARDS_ROOT="$PWD/.lake/finch-dense-validation"
d=papers/plane-diameter/dense-cases
bash "$d/prepare.sh" 2
bash "$d/run.sh" N02_1_0_0 gridtiles 0
bash "$d/run.sh" N02_1_0_0 0 66
bash "$d/run.sh" N02_1_0_0 all 0
bash "$d/prepare.sh" 1
bash "$d/run.sh" N01_1_0_0 gridtiles 0
bash "$d/run.sh" N01_1_0_0 0 197
bash "$d/run.sh" N01_1_0_0 all 0
~~~

Row ranges accept an exclusive end, can run separately, and skip a file
only after its prior Lean invocation succeeded. Delete the build and log
folders under the chosen root for a cold check. Inspect `FinalCertificate.log`,
which prints the final theorem's axioms. The larger case `n=1` has 197
distance row chunks of eight rows each. Its final row scans are grouped
into bounded-size modules; all groups and the single final comparison
are checked by Lean. See [the completed checks](VERIFIED.md).
