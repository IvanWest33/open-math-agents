# Digit 7 in powers of 3

For every integer exponent from 40,000 through 1,000,000,000, the two independent computations find a 7 within the last 202 decimal digits of the power. The units digit has position zero.

| First 7 | Exponents |
| --- | ---: |
| In the last 128 digits | 999,958,739 |
| At positions 128 through 159 | 1,219 |
| At positions 160 through 201 | 43 |

The deepest first 7 occurs at position 201 for exponent 181,233,333. A suffix of 201 digits misses this example. The exact first positions of all 1,262 reported outliers are proved in [Positions.lean](Positions.lean) using kernel evaluation, including this lower bound. The absence of further outliers across the full interval is a computational result. Two upper cardinality bounds in the accompanying reduction remain to be proved in Lean.

## Reproduce the searches

The first program maintains the last 256 digits in 16 decimal limbs. Its output includes the full histogram of the first 7 and all exponents whose first 7 occurs at position 160 or later.

```sh
c++ -std=c++17 -O3 scan.cpp -o scan
./scan > census.new
cmp census.new census.txt
```

The second uses GMP. It screens the last 18 digits, checks another 110 digits by multiplying a block seed by precomputed powers of 3, and recomputes each remaining power directly by modular exponentiation. Its output lists the exponent and the first position for every case reaching position 128.

```sh
c++ -std=c++17 -O3 recheck.cpp -lgmpxx -lgmp -o recheck
./recheck > outliers.new
cmp outliers.new outliers.txt
```

In the project's pinned Mathlib environment, run `lake env lean Positions.lean` to replay the individual witnesses. No generated census is imported into Lean.
