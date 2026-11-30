# Prescribing the first 32 Fourier coefficients at level 96

The target is H2 of A003185.R2. It asks whether the map sending a weight-six cusp form on Γ₀(96) to its coefficients at q through q³² is onto ℂ³².

Orders.lean gives 32 explicit eta quotients. Row m represents the product of η(dz) raised to the listed signed exponents. Number the rows starting at 1. The Lean kernel checks the following for every row.

* The sum of the exponents is 12, giving weight six.
* The sum of d times its exponent is 24m. The leading term in the eta product expansion is therefore qᵐ with coefficient one.
* The second level-96 congruence holds, and the exponents of 2 and 3 in the character product are even.
* The numerator in Ligozat’s order formula is strictly positive for every cusp denominator dividing 96.

For example, row 31 gives η(4z)⁶η(96z)⁸/η(24z)². Twenty-nine rows use only nonnegative exponents. The other three give the missing orders 28, 29 and 31.

Interpolation.lean proves that once the rows are realized as cusp forms with those leading terms, H2 follows. Starting at the coefficient of q, add a multiple of the next form to set its coefficient to the requested value. All earlier coefficients stay fixed by the leading-order condition.

The remaining Lean work is to realize these eta quotients as bundled cusp forms at level 96 and identify their leading terms in Mathlib’s qExpansion. The standard Newman congruences and Ligozat cusp-order formula supply this implication mathematically. [Rouse and Webb, pp. 1–2](https://educ.jmu.edu/~webbjj/papers/onspacesetaQ.pdf)

Orders.lean needs only the pinned Mathlib environment. Interpolation.lean imports the published parent module OMAReductions.R_oeis_a003185_R2, built using the project checker’s layout. Both files print their axiom audits.

