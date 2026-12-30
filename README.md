# Bhattacharya's Balanced Grid Coloring Conjecture for s_2(m) <= 2 (All n): Axiom-Free Lean 4 Proof

Version 1.0.1

We prove Bhattacharya's formula whenever either dimension parameter has binary digit sum at most two. Theorem S treats sparse binary expansions of arbitrary length.

Let $B(m, n)$ denote the number of black/white colorings of a $2m \times 2n$ grid such that every row contains $n$ black cells and every column contains $m$ black cells (OEIS [A376935](https://oeis.org/A376935); fixed column $m = 6$ is OEIS [A172558](https://oeis.org/A172558)). Let $s_2(x)$ denote the binary digit sum (Hamming weight) of $x$, and let $v_2(x)$ denote the 2-adic valuation of $x$ (the largest exponent $e$ with $2^e \mid x$). Bhattacharya conjectured that

$$v_2(B(m, n)) = s_2(m)\, s_2(n) \qquad \text{for all } m, n \ge 0.$$

## Main results

All public definitions and theorem statements are exposed directly in [`BalancedGrid/PublicTheorem.lean`](BalancedGrid/PublicTheorem.lean) and [`BalancedGrid/Main.lean`](BalancedGrid/Main.lean):

1. **Gap-free two-term theorem (`bhattacharya_two_pow`, `bhattacharya_two_pow_dvd`)**: For all natural numbers $a > b \ge 0$ and all $n \ge 0$,
   $$v_2\!\left(B(2^a + 2^b, n)\right) = 2\, s_2(n).$$
   This includes the column $m = 6 = 2^2 + 2^1$ for all $n$ (`bhattacharya_col6`, OEIS A172558) and every small-gap two-term family ($m = 6, 10, 12, 20, 24, \dots$).
2. **Complete `s_2 <= 2` theorem (`bhattacharya_s2_le_two`, `bhattacharya_s2_le_two_dvd`)**: For all natural numbers $m, n \ge 0$, if $s_2(m) \le 2$ or $s_2(n) \le 2$, then
   $$v_2(B(m, n)) = s_2(m)\, s_2(n).$$
   This combines the gap-free $s_2(n) \le 2$ constant-term proof with transpose symmetry $B(m, n) = B(n, m)$ (`B_symm`).
3. **Definition-independent public statements (`bhattacharya_two_pow_independent`, `bhattacharya_s2_le_two_independent`)**: Restate Theorems 1 and 2 directly in terms of any duplicate-free list enumeration $L$ of balanced $2m \times 2n$ colorings `G : Nat -> Nat -> Bool` (`EnumeratesBalancedGrids m n L`, proved to exist for all $m, n$ in `exists_balanced_grid_enumeration`) and any function `s : Nat -> Nat` satisfying the standard binary digit-sum recurrence (`s 0 = 0`, `s (2k) = s k`, `s (2k + 1) = s k + 1`), using only core divisibility `∣`.
4. **General sparse binary-exponent theorem (`bhattacharya_sparse`, `bhattacharya_three_pow`, `lemma_gap`, `bhattacharya_pow2`)**: For any $h \ge 1$ and strictly decreasing exponents $e_0 > e_1 > \dots > e_{h-1}$ satisfying $e_i - e_{i+1} \ge (h - 1 - i)\, s_2(n)$ (so $e_0 - e_1 \ge (h - 1) s_2(n)$, ..., $e_{h-2} - e_{h-1} \ge s_2(n)$), $v_2(B(\sum 2^{e_i}, n)) = h\, s_2(n)$ (Theorem S).

## Relation to prior work

The two-term theorem and Theorem S extend Beluhov's Theorems 1.1 and 1.2 and Proposition 3.1 in *Powers of 2 in Balanced Grid Colourings*, *ECA* 6:1 (2026), #S2R3 ([arXiv:2504.21451](https://arxiv.org/abs/2504.21451)). See also Beluhov, *ECA* 6:2 (2026), #S2R15 ([arXiv:2506.12789](https://arxiv.org/abs/2506.12789)). [Section 4 of the proof](PROOFS.md) gives the comparison and discusses the open column $m=7$.

## Verification

Use Lean 4.37.1 and Python 3.10 or later. Run both commands from the package root.

```bash
python3 -I -B -X utf8 verify.py
python3 -I -B -X utf8 verify.py --force-fail
```

The first command checks `MASTER_CHECKSUMS.sha256`, builds the 20 modules, verifies the statements of the 20 public theorems and checks the axiom dependencies of all declarations. It runs `leanchecker` when available and reports `FloatOps=0 BAD=0 EXIT=0` on success. The second command tests the detection of altered files, statements, proofs and numerical values and returns 1.

The integer checks compare enumeration, column transfer and the constant-term formula $B(m, n) = \binom{2n}{n}\mathrm{CT}(A_m^n)$ on small grids. They include the following examples.

- Exact computation of $B(6, 7) = 24197157773366540262083203214418624$ ($v_2 = 6 = 2 s_2(7)$) by two exact methods, matching OEIS [A172558](https://oeis.org/A172558) ($n = 0 \dots 9$ computed directly; all 40 terms $n = 0 \dots 39$ checked for $v_2(B(6, n)) = 2 s_2(n)$).
- Direct pure-integer verification of $B(18, 7) \equiv 64 \pmod{512}$ ($v_2(B(18, 7)) = 6 = 2 s_2(7)$), plus small-gap cells $(10, 7)$ and $(12, 7)$ ($v_2 = 6$).
- Direct algebraic checks of Frobenius folding $E^{2^{i+1}} = E^{2^i}\langle 2 \rangle + 2^{i+1} K_i$ and the exact constant-term congruence $\mathrm{CT}(A^{2^e + r}) \equiv \mathrm{CT}(A)\mathrm{CT}(A^r) \pmod{2^{s_2(r) + 2}}$.

To build the library separately, run `lake build BalancedGrid`.

## Archive Layout

- `README.md`: Results, references and verification instructions
- `PROOFS.md`: Proofs and theorem-to-module correspondence table
- `BalancedGrid.lean`: Library root module
- `BalancedGrid/PublicTheorem.lean`: Transparent definitions (`IsBalancedGrid`, `EnumeratesBalancedGrids`, `B_eq_unfolded`, `V2_iff_dvd`, `s2_unique`) and public theorem signatures
- `BalancedGrid/Main.lean`: Unified theorem exports (`bhattacharya_two_pow`, `bhattacharya_s2_le_two`, `bhattacharya_sparse`, `bhattacharya_three_pow`, `lemma_gap`, `bhattacharya_pow2`, `B_symm`)
- `BalancedGrid/*.lean`: 17 proof modules in addition to `Main` and `PublicTheorem`
- `lean-toolchain`, `lakefile.toml`, `.gitattributes`: Toolchain pin, Lake manifest, and LF normalization rule
- `verify.py`: Standalone Python 3.10+ stdlib verifier (`FloatOps = 0`) and `--force-fail` negative-control suite
- `CITATION.cff`, `LICENSE`, `MASTER_CHECKSUMS.sha256`: Citation metadata, dual license (CC BY 4.0 / MIT), and SHA-256 manifest

## Citation and license

KΛRMA Research · [First edition](https://doi.org/10.5281/zenodo.25632942) · KARMA082@proton.me

See [`CITATION.cff`](CITATION.cff) (version `1.0.1`, author `KΛRMA Research`). Documentation and proof expositions are licensed under CC BY 4.0 International; Lean 4 formalization files and Python verification code are licensed under the MIT License (see [`LICENSE`](LICENSE)).

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
