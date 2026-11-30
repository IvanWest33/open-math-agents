# Shallit’s minimal decimal powers of two

A071071 asks whether the minimal powers under deletion of decimal digits are exactly 1, 2, 4, 8 and 65536. Digits can be deleted anywhere, and the remaining digits keep their order.

The reduction proves that all five values are minimal. Every further minimal value would equal 16^n for n > 4100. For 5 ≤ n ≤ 4100 the Lean kernel finds a 1, 2, 4 or 8 among the last twenty digits of every 16^n. For larger n a possible counterexample must omit all four digits and must also avoid 65536 as a scattered subsequence. Since the units digit is 6, read the higher digits from right to left and look for 3, 5, 5, 6 in that order. H1 treats the case where the first pair 3, 5 never completes. H2 treats the case where it completes but the remaining pair 5, 6 never does. Both exclusions for all n > 4100 remain open.

The companion file Transfer.lean proves two unconditional results.

* `minimal_finite` applies Higman’s lemma to decimal strings over a ten-element alphabet. An infinite sequence of distinct minimal powers would contain two comparable members, contradicting minimality.
* `extra_scale_bound` counts possible additional exponents. If N ≤ 5^(d+1), then at most d+2+4·3^d integers k with 16 < k < 4N can give an additional minimal power 2^k. The map k ↦ k/4 injects these exponents into the exceptional powers counted for A137998.

## Checking the files

Use the formal-conjectures revision pinned in data/catalog.json. In its Lake environment, put the build directory on LEAN_PATH. Copy statements/oeis-a071071.lean to OMAStatements/S_oeis_a071071.lean in that directory and reductions/oeis-a071071.R1.lean to OMAReductions/R_oeis_a071071_R1.lean. Copy Suffix.lean, Count.lean and Sparse.lean from notes/A137998 and Transfer.lean from this directory to the build directory. Compile each file there with `lean -o <module>.olean <module>.lean` in this order.

1. OMAStatements/S_oeis_a071071
2. OMAReductions/R_oeis_a071071_R1
3. Suffix
4. Count
5. Sparse
6. Transfer

Transfer prints both axiom audits. The signed commit includes the same three A137998 modules used for the original suffix calculation. [Earlier verified A137998 files](https://github.com/IvanWest33/open-math-agents/tree/7aeb64e78f2c228f89caefbd68b4612902ecd0ea/notes/A137998)

