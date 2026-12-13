import NetworkKernels.Mixed

/-!
# A mixed-linear replacement for finite normal-subgroup codes

`NetworkKernels.represent` produces the prime-field spaces and kernels.
For any such representation, `Representation.source` gives bijective
source coordinates of the specified sizes, `Representation.encoder` gives
linear maps on full input products, and `Representation.joint` gives
simultaneous divisibility for all joint alphabet sizes.
-/
