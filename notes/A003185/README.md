# Prescribing 32 coefficients and dividing by a weight-two eta quotient

All files use the pinned Left to Solve Lean environment and its published parent module `OMAReductions.R_oeis_a003185_R2`. Compile Orders, Interpolation, Leading, Division and GlobalDivision in that order, with their directory on LEAN_PATH.

## Interpolation in weight six

Orders lists 32 weight-six eta quotients of level 96 and checks the integer conditions for each. Leading proves that an eta quotient of leading order m has Fourier coefficient 1 at m and 0 below m. It extracts qᵐ from the Dedekind eta product and proves the remaining Euler product is analytic and equal to 1 at zero. Interpolation then sets the coefficients of q through q³² in succession. The project submission includes the holomorphy check on the upper half plane and decay at infinity. [PR #145127](https://github.com/lefttosolve2/open-math-agents/pull/145127)

## Division in every integral weight

For H4 let D(z) = η(16z)² η(96z)¹² / (η(32z)⁴ η(48z)⁶). Division proves that D never vanishes on the upper half plane. It checks the weight, congruences, character parities and all twelve cusp-order numerators. In the normalization used in the code the numerator is zero at every proper divisor of 96 and 73,728 at denominator 96. D has leading term q³² at infinity.

For any level-96 cusp form f, its first 32 positive Fourier coefficients vanish exactly when its analytic function near q = 0 factors as q·b(q)·D(q) for some b analytic at zero. The constant coefficient of a cusp form already vanishes. This extra factor q proves that the pointwise quotient f/D tends to zero at infinity.

GlobalDivision proves H4 under two remaining hypotheses. First, D must be realized as a bundled weight-two modular form on Γ₀(96). Second, for each integral determinant-one matrix outside Γ₀(96), the absolute value of the corresponding weight-two slash of D must eventually be bounded below by a positive constant at infinity. With these hypotheses the proof constructs f/D as a cusp form of weight k for every input of weight k+2 satisfying the coefficient condition. In the reverse direction it uses multiplication of Fourier expansions.

The numeric cusp-order test is checked in Lean. Applying it to obtain the analytic bounds at the other cusps still requires a proof. The classical eta-quotient criterion and Ligozat order formula are recorded on pp. 1–2 of Rouse and Webb. [Rouse and Webb](https://educ.jmu.edu/~webbjj/papers/onspacesetaQ.pdf)
