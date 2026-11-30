# Which powers of 16 could omit 1, 2, 4 and 8?

For each d ≥ 0, exactly 4·3^d recurring suffixes of width d+2 omit all four digits. For each such suffix there is at most one exponent from 5^d through 5^(d+1)−1 that can produce it. In particular, among the first 5^(d+1) exponents at most d+2+4·3^d can omit all four digits. These are upper bounds on exceptions to the digit condition, including the known example at n=4.

* **Suffix.lean** proves that a suffix s of width w>0 occurs arbitrarily late exactly when 2^w divides s and s is 1 modulo 5. Modulo 5^w, the order of 16 is 5^(w−1).
* **Count.lean** enumerates the possible suffixes. If a suffix s of width w has carry c=s/2^w, a digit b may be prepended when c+b·5^w is even. The new carry is half that sum. An even carry permits two digits and an odd carry permits four. In each case half of the successors have even carry. This gives the exact count.
* **Sparse.lean** proves the finite bound and proves that the proportion of exponents omitting all four digits tends to zero. The conjecture asks whether n=4 is the only exception.

In the pinned Mathlib environment, compile the files in that order with the folder on LEAN_PATH. Each prints its axiom audit.

## Finite computation

The C++ program checks all exponents from 0 through 244,140,624 by rolling the last 72 digits. It accepts decimal digits 1, 2, 4 and 8. The Python program reconstructs the possible exponents independently by lifting discrete logarithms and checks the last 38 digits by modular exponentiation. Both return the known exception 4. The deepest first hit is at zero-based position 37 for n=30,617,335. Both are reproducible computations; a Lean proof covering the entire finite range remains open.

```sh
c++ -O3 -std=c++17 finite.cpp -o finite && ./finite
python3 sparse_scan.py
```
