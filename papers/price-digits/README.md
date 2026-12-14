<!-- 15 tpp -->
# Prices on zero-sum-free sequences and finite differences

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PriceDigits.lean) · [Modules](../../formal/PriceDigits/) · [Finite checks](../../tools/check_prices.py)

Give each allowed label in an abelian p-group any positive price.
A [greedy scan of p-power multiples](../../formal/PriceDigits/Slots.lean) computes
the [maximum cost](../../formal/PriceDigits/Optimal.lean) with no nonempty zero sum.
It gives a [unique tiling by bounded sums](../../formal/PriceDigits/Uniform.lean)
and the [cyclic indices along a flag](../../formal/PriceDigits/Chain.lean).
For mixed finite differences modulo **p^(b+1)**, the [sharp maximum](../../formal/PriceDigits/Threshold.lean)
is the same cost **plus b times the largest price times totient of order**
(maximum of the product over nonzero labels). The paper identifies
both convex hulls, computes an exact signed count at the constructed
optimum, gives a short exact sequence rule and describes a filtered
complete intersection. These further consequences are paper arguments.
