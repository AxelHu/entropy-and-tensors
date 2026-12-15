import CircuitProof.Reduction

/-!
# Separating Eliminate from ordinary Cauchy–Schwarz

`CircuitProof.separation` takes the input to be the three binary slots
whose sum is zero, the output four binary slots whose sum is zero. Three
are tracked positively, in bijection with the source; the last is free.
Even one singleton Eliminate suffices, whereas no ordinary derivation
works (not even with arbitrary set maps and no bound on step count).

* `classification`, `extra_iff` give the two full criteria in this
  relaxed syntax for any binary source circuit with at least three slots,
  any family of binary output readouts with a common zero, and any signed
  partial tracking. The witness in `Cut` is a finite family of parity
  dependences covering each tracked slot exactly once.
* `circuits_iff` compares two circuits under a total request.
* `extra_sound` proves preservation of exact identities for the rule with
  an arbitrary partial matching.
* `Colouring.reduction` gives the equivalence with graph 3-colourability.
  `Colouring.nonzero` and `Colouring.distinct` check the promised restrictions.

The paper explains why the positive constructions use only linear maps
when the readouts are linear. Complexity classes, counting the steps,
the extension to general coefficients, the Fourier estimates and the
integer presentation for general Eliminate are manuscript arguments.
-/
