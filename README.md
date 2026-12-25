# Bhattacharya's Balanced Grid Coloring Conjecture for s_2(m) <= 2 (All n): Axiom-Free Lean 4 Proof

Status: **v1.0.0** (public prior-art baseline checked **25 December 2026**)

This self-contained cleanroom archive provides a complete, Mathlib-free, **axiom-free** (`#print axioms` reports an empty axiom list `[]`, using none of `propext`, `Classical.choice`, or `Quot.sound`) Lean 4 proof of Bhattacharya's 2-adic valuation conjecture for balanced grid colorings across the entire `s_2(m) <= 2` or `s_2(n) <= 2` regime, with no gap restriction on the binary exponents.

Let $B(m, n)$ denote the number of black/white colorings of a $2m \times 2n$ grid such that every row contains $n$ black cells and every column contains $m$ black cells (OEIS [A376935](https://oeis.org/A376935); fixed column $m = 6$ is OEIS [A172558](https://oeis.org/A172558)). Let $s_2(x)$ denote the binary digit sum (Hamming weight) of $x$, and let $v_2(x)$ denote the 2-adic valuation of $x$ (the largest exponent $e$ with $2^e \mid x$). Bhattacharya conjectured that

$$v_2(B(m, n)) = s_2(m)\, s_2(n) \qquad \text{for all } m, n \ge 0.$$

## Main Results Formalized (Zero Axioms, No Mathlib)

All public definitions and theorem statements are exposed directly in [`BalancedGrid/PublicTheorem.lean`](BalancedGrid/PublicTheorem.lean) and [`BalancedGrid/Main.lean`](BalancedGrid/Main.lean):

1. **Gap-free two-term theorem (`bhattacharya_two_pow`, `bhattacharya_two_pow_dvd`)**: For all natural numbers $a > b \ge 0$ and all $n \ge 0$,
   $$v_2\!\left(B(2^a + 2^b, n)\right) = 2\, s_2(n).$$
   No lower bound on the gap $a - b$ is required. In particular, this settles the open column $m = 6 = 2^2 + 2^1$ for all $n$ (`bhattacharya_col6`, OEIS A172558) and every small-gap two-term family ($m = 6, 10, 12, 20, 24, \dots$).
2. **Complete `s_2 <= 2` theorem (`bhattacharya_s2_le_two`, `bhattacharya_s2_le_two_dvd`)**: For all natural numbers $m, n \ge 0$, if $s_2(m) \le 2$ or $s_2(n) \le 2$, then
   $$v_2(B(m, n)) = s_2(m)\, s_2(n).$$
   This combines the gap-free $s_2(n) \le 2$ constant-term proof with an axiom-free formalization of transpose symmetry $B(m, n) = B(n, m)$ (`B_symm`).
3. **Definition-independent public statements (`bhattacharya_two_pow_independent`, `bhattacharya_s2_le_two_independent`)**: Restate Theorems 1 and 2 directly in terms of any duplicate-free list enumeration $L$ of balanced $2m \times 2n$ colorings `G : Nat -> Nat -> Bool` (`EnumeratesBalancedGrids m n L`, proved to exist for all $m, n$ in `exists_balanced_grid_enumeration`) and any function `s : Nat -> Nat` satisfying the standard binary digit-sum recurrence (`s 0 = 0`, `s (2k) = s k`, `s (2k + 1) = s k + 1`), using only core divisibility `∣`.
4. **General sparse binary-exponent theorem (`bhattacharya_sparse`, `bhattacharya_three_pow`, `lemma_gap`, `bhattacharya_pow2`)**: For any $h \ge 1$ and strictly decreasing exponents $e_0 > e_1 > \dots > e_{h-1}$ satisfying $e_i - e_{i+1} \ge (h - 1 - i)\, s_2(n)$ (so $e_0 - e_1 \ge (h - 1) s_2(n)$, ..., $e_{h-2} - e_{h-1} \ge s_2(n)$), $v_2(B(\sum 2^{e_i}, n)) = h\, s_2(n)$ (Theorem S), strictly tightening the gap threshold $h\, s_2(n) + 1$ of Beluhov's Proposition 3.1.

## Priority Claim and Prior-Art Baseline

**Priority claim**: As of 25 December 2026, this work establishes a strict generalization of Beluhov's Theorems 1.1, 1.2, and Proposition 3.1 in *Powers of 2 in Balanced Grid Colourings*, *Enumerative Combinatorics and Applications* 6:1 (2026), Article #S2R3 ([arXiv:2504.21451](https://arxiv.org/abs/2504.21451)), which proved Bhattacharya's conjecture for $m = 2^k$ and $m = 2^k + 1$ (all $n$) and for sufficiently sparse exponents (Proposition 3.1), and identified $m = 6$ as the smallest open column (Section 9); see also Beluhov, *ECA* 6:2 (2026), Article #S2R15 ([arXiv:2506.12789](https://arxiv.org/abs/2506.12789)). Prior-art verification completed on 25 December 2026 across arXiv, OpenAlex, Zenodo, GitHub repositories and global code indexes, Sourcegraph, and public Lean 4 formalization collections found zero prior proofs or formalizations of the gap-free $s_2(m) \le 2$ (all $a > b$, all $n$) theorem.

Released by KΛRMA Research. First public release: 25 December 2026 (UTC), doi:10.5281/zenodo.25632942. Contact: KARMA082@proton.me.

## Proved Scope vs. Open Boundary

| Region | Status | Formalization / Notes |
|---|---|---|
| $s_2(m) \le 2$ or $s_2(n) \le 2$ (all $m, n \ge 0$) | **Proved (Lean 4, 0 axioms)** | `bhattacharya_s2_le_two`, `bhattacharya_two_pow`, `bhattacharya_s2_le_two_independent` |
| Sparse $h$-term $m = \sum_{i=0}^{h-1} 2^{e_i}$ with $e_i - e_{i+1} \ge (h-1-i)s_2(n)$ (and transpose) | **Proved (Lean 4, 0 axioms)** | `bhattacharya_sparse`, `bhattacharya_three_pow` (e.g. $(521, 7)$ with $521 = 2^9 + 2^3 + 1$, outside both Part I and Beluhov's Proposition 3.1) |
| $s_2(m) \ge 3$ and $s_2(n) \ge 3$ outside Theorem S (both $(m, n)$ and $(n, m)$) | **Open (infinite families)** | Minimal pair outside the hypotheses of the theorems in this release: $(m, n) = (7, 7)$ (`scope_boundary_6_7_vs_7_7`); the single value $B(7, 7)$ and $v_2(B(7, 7)) = 9$ are already known numerically (OEIS [A058527](https://oeis.org/A058527), [A172559](https://oeis.org/A172559); Beluhov, Section 1, checking $m = 7, n \le 30$), while the infinite column $m = 7$ and the general regime $s_2(m), s_2(n) \ge 3$ remain open |

## Independent Verification (ZIP Archive or Git Clone)

### Requirements

- **Lean 4**: `leanprover/lean4:v4.37.1` (pinned in [`lean-toolchain`](lean-toolchain); no Mathlib or external Lake packages required)
- **Python**: Python 3.10+ (standard library only, exact integer arithmetic with `FloatOps = 0`)
- **Optional external kernel checker**: `leanchecker` (automatically executed when present on `PATH`)

### Run Full Verification

The archive includes `.gitattributes` (`* -text`) so LF line endings and SHA-256 checksums are preserved identically in both ZIP extraction and `git clone` checkouts (including on Windows). `verify.py` automatically ignores any `.git/` directory, `.lake/` build cache, and `lake-manifest.json` when verifying `MASTER_CHECKSUMS.sha256`.

From the root of the extracted ZIP directory or `git clone` working tree:

```bash
python3 -I -B -X utf8 verify.py
```

(On Windows PowerShell, either `python -I -B -X utf8 verify.py` or plain `python verify.py` works directly.)

A passing run prints `FloatOps=0 BAD=0 EXIT=0` and performs all five checks in an isolated temporary build directory without modifying the release tree:
1. **Checksum integrity**: Verifies every tracked file against `MASTER_CHECKSUMS.sha256` (ignoring `.git/`, `.lake/`, and `lake-manifest.json` if present) and checks that `verify.py` itself contains `FloatOps = 0` via AST inspection.
2. **Clean serial Lean 4 build**: Compiles all 20 modules in dependency order using `lean -j1 -DautoImplicit=false -DwarningAsError=true` with zero warnings and zero `sorry` / `native_decide`.
3. **Zero-axiom verification**: Compiles an independent temporary probe file importing `BalancedGrid`, locking the exact full statements of all 20 public theorems, running `#print axioms` on every public theorem, and sweeping every declaration across all 20 `BalancedGrid` modules to confirm zero axiom usage (`[]`).
4. **Independent kernel check (`leanchecker`)**: Runs `leanchecker BalancedGrid` against the freshly built `.olean` files whenever `leanchecker` is installed on `PATH`.
5. **Independent pure-integer numerical cross-checks (`FloatOps = 0`)**:
   - Exact brute-force enumeration vs. column-transfer DP vs. first-row constant-term formula $B(m, n) = \binom{2n}{n}\mathrm{CT}(A_m^n)$ (equivalently first-column normalization in the transposed $2n \times 2m$ convention) on small grids.
   - Exact computation of $B(6, 7) = 24197157773366540262083203214418624$ ($v_2 = 6 = 2 s_2(7)$) by two independent exact methods, matching OEIS [A172558](https://oeis.org/A172558) ($n = 0 \dots 9$ computed directly; all 40 terms $n = 0 \dots 39$ checked for $v_2(B(6, n)) = 2 s_2(n)$).
   - Direct pure-integer verification of $B(18, 7) \equiv 64 \pmod{512}$ ($v_2(B(18, 7)) = 6 = 2 s_2(7)$), plus small-gap cells $(10, 7)$ and $(12, 7)$ ($v_2 = 6$).
   - Direct algebraic checks of Frobenius folding $E^{2^{i+1}} = E^{2^i}\langle 2 \rangle + 2^{i+1} K_i$ and the exact constant-term congruence $\mathrm{CT}(A^{2^e + r}) \equiv \mathrm{CT}(A)\mathrm{CT}(A^r) \pmod{2^{s_2(r) + 2}}$.

### Negative-Control Verification (`--force-fail`)

Run the negative-control suite (checksum tamper, `sorry` injection, custom axiom injection, `propext` injection, weakened theorem statement, altered definition, and numerical value perturbation; every mutant must be rejected, exiting with `EXIT=1`):

```bash
python3 -I -B -X utf8 verify.py --force-fail
```

### Optional Lake Build

To build with Lake directly (using the pinned `lean-toolchain` and `lakefile.toml`):

```bash
lake build BalancedGrid
```

Because `verify.py` ignores `.lake/` and `lake-manifest.json`, running `python verify.py` in the same directory after `lake build` still passes with `BAD=0 EXIT=0`.

## Archive Layout

- `README.md`: Overview, priority claim, proved vs. open scope, and verification instructions
- `PROOFS.md`: Self-contained mathematical proof overview and theorem-to-module correspondence table
- `BalancedGrid.lean`: Library root module
- `BalancedGrid/PublicTheorem.lean`: Transparent definitions (`IsBalancedGrid`, `EnumeratesBalancedGrids`, `B_eq_unfolded`, `V2_iff_dvd`, `s2_unique`) and public theorem signatures
- `BalancedGrid/Main.lean`: Unified theorem exports (`bhattacharya_two_pow`, `bhattacharya_s2_le_two`, `bhattacharya_sparse`, `bhattacharya_three_pow`, `lemma_gap`, `bhattacharya_pow2`, `B_symm`)
- `BalancedGrid/*.lean`: 17 self-contained proof modules (zero Mathlib, zero axioms)
- `lean-toolchain`, `lakefile.toml`, `.gitattributes`: Toolchain pin, Lake manifest, and LF normalization rule
- `verify.py`: Standalone Python 3.10+ stdlib verifier (`FloatOps = 0`) and `--force-fail` negative-control suite
- `CITATION.cff`, `LICENSE`, `MASTER_CHECKSUMS.sha256`: Citation metadata, dual license (CC BY 4.0 / MIT), and SHA-256 manifest

## Citation and License

See [`CITATION.cff`](CITATION.cff) (version `1.0.0`, author `KΛRMA Research`). Documentation and proof expositions are licensed under CC BY 4.0 International; Lean 4 formalization files and Python verification code are licensed under the MIT License (see [`LICENSE`](LICENSE)).
