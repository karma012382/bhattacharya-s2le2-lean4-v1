# Self-Contained Mathematical Proof Overview

This document gives a complete, self-contained mathematical exposition of the theorems formalized without axioms in the `BalancedGrid` Lean 4 library, together with a module-by-module correspondence table and a precise boundary comparison with prior literature.

## 1. Definitions and Notation

For natural numbers $m, n \ge 0$, let $B(m, n)$ denote the number of $2m \times 2n$ binary ($0$-$1$) matrices in which every row has sum $n$ and every column has sum $m$. Equivalently, by matrix transposition ($B(m, n) = B(n, m)$, proved constructively in `BalancedGrid/Symm.lean` as `c1_symm` and re-exported as `B_symm`), $B(m, n)$ is the number of $2n \times 2m$ binary matrices with row sums $m$ and column sums $n$.

- $s_2(x)$ denotes the binary digit sum of $x \in \mathbb{N}$, uniquely characterized (`s2_unique`) by
  $$s_2(0) = 0, \qquad s_2(2k) = s_2(k), \qquad s_2(2k + 1) = s_2(k) + 1.$$
- $\mathrm{V2}(x, e)$ denotes $\exists q \in \mathbb{N},\; x = 2^e(2q + 1)$, proved equivalent (`V2_iff_dvd`) to $2^e \mid x$ and $2^{e+1} \nmid x$, i.e., $v_2(x) = e$ with $x > 0$.

Bhattacharya's conjecture asserts that $v_2(B(m, n)) = s_2(m)\, s_2(n)$ for all $m, n \ge 0$.

---

## 2. Part I: Gap-Free Proof for $s_2(m) \le 2$ or $s_2(n) \le 2$

By transpose symmetry $B(m, n) = B(n, m)$ (`B_symm`), it suffices to prove $v_2(B(m, n)) = s_2(m)\, s_2(n)$ whenever $s_2(n) \le 2$ and $m \ge 0$ is arbitrary. The boundary case $n = 0$ gives $B(m, 0) = 1$ and $v_2(1) = 0 = s_2(m)\cdot 0$ (`B_zero_right`). Assume therefore $n = n' + 1 \ge 1$ with $s_2(n) \in \{1, 2\}$, and write $N = 2n - 1 = 2n' + 1$.

### Step 1. First-row normalization as a Laurent constant term (`BalancedGrid/Bridge.lean`)

Consider a $2n \times 2m$ balanced binary matrix (with $2m$ columns of length $2n$, each having $n$ ones, and each of the $2n$ rows having $m$ ones). Fix the first row; there are $\binom{2m}{m}$ choices for its $m$ ones and $m$ zeros. Permuting columns to group the $m$ columns starting with $1$ and the $m$ columns starting with $0$:

- In the $m$ columns starting with $1$, the remaining $N = 2n - 1$ entries of each column form a binary vector of weight $n - 1$.
- In the $m$ columns starting with $0$, the remaining $N$ entries of each column form a binary vector of weight $n$; complementing each of those $m$ columns yields a binary vector of length $N$ and weight $n - 1$.

A pair of $m$-tuples of weight-$(n-1)$ vectors in $\{0, 1\}^N$ forms a balanced matrix if and only if their coordinate-wise sum vectors agree. Translating this into $N$-variable Laurent polynomials over $\mathbb{N}$:

Let $E(y_1, \dots, y_N) = e_{n-1}(y_1, \dots, y_N) = \sum_{|S| = n-1} \prod_{i \in S} y_i$, let $\bar{E}(y) = E(y_1^{-1}, \dots, y_N^{-1})$, and set $A = E \bar{E}$. Let $\mathrm{CT}(P)$ denote the constant term $[y^0] P$. Then:

$$B(m, n) = \binom{2m}{m} \cdot \mathrm{CT}(A^m) \qquad (\text{theorem } \texttt{B\_ct}).$$

By Kummer's theorem (`kummer` in `BalancedGrid/Val.lean`), $v_2\!\left(\binom{2m}{m}\right) = s_2(m)$. Hence it suffices to show:
- $v_2(\mathrm{CT}(A^m)) = 0$ when $s_2(n) = 1$ (`exact0`), and
- $v_2(\mathrm{CT}(A^m)) = s_2(m)$ when $s_2(n) = 2$ (`exact1`).

Note that $\mathrm{CT}(A) = \binom{2n-1}{n-1}$ (`ct_Ab`), and by Kummer's theorem (`V2_half`),
$$v_2\!\left(\binom{2n-1}{n-1}\right) = s_2(n) - 1,$$
which equals $0$ when $s_2(n) = 1$ and equals $1$ when $s_2(n) = 2$.

### Step 2. Iterated Frobenius folding (`BalancedGrid/Frob.lean`)

For any polynomial $P(y_1, \dots, y_N)$ and integer $s \ge 1$, write $P\langle s \rangle = P(y_1^s, \dots, y_N^s)$ for the $s$-fold exponent dilation. Expanding the square of a sum of monomials with nonnegative integer coefficients gives

$$P^2 = P\langle 2 \rangle + 2 K_0,$$

where $K_0$ has nonnegative integer coefficients and inherits coordinate-permutation symmetry whenever $P$ is symmetric. By induction on $i \ge 0$, setting $K_{i+1} = P^{2^i}\langle 2 \rangle K_i + 2^i K_i^2$, we obtain the exact nonnegative-integer identity (`sq_step`):

$$P^{2^{i+1}} = P^{2^i}\langle 2 \rangle + 2^{i+1} K_i,$$

where every $K_i$ is symmetric under coordinate permutations whenever $P$ is symmetric (`sy_Kf`). Applying this to $E$ and its reciprocal $\bar{E}$ yields the corresponding folding identities for $A = E \bar{E}$.

### Step 3. Constant-term truncation (`BalancedGrid/Poly.lean`, `BalancedGrid/Core.lean`)

Every monomial occurring in $A = E\bar{E}$ has each exponent in $\{-1, 0, 1\}$. Therefore every monomial in $A^r$ has all exponents bounded in absolute value by $r$. If $r < 2^k$, no non-constant monomial of $G\langle 2^k \rangle$ (whose nonzero exponents are nonzero multiples of $2^k$) can cancel any monomial of $A^r$. Consequently (`ct_cut`):

$$\mathrm{CT}\!\left(G\langle 2^k \rangle \cdot A^r\right) = \mathrm{CT}(G) \cdot \mathrm{CT}(A^r) \qquad \text{for all } 0 \le r < 2^k.$$

### Step 4. Divisibility from coordinate symmetry (`BalancedGrid/Bridge.lean`)

If a Laurent polynomial $X(y_1, \dots, y_N)$ is invariant under all permutations of the $N$ variables, then in the expansion of $\mathrm{CT}(A \cdot X) = \mathrm{CT}(E \cdot (\bar{E} X))$, every weight-$(n-1)$ subset $S \subseteq \{1, \dots, N\}$ of $E$ contributes the exact same constant-term contribution to $\bar{E} X$. Since there are $\binom{N}{n-1} = \binom{2n-1}{n-1}$ such subsets (`ct_Ab_dv`),

$$\binom{2n-1}{n-1} \;\Big|\; \mathrm{CT}(A \cdot X) \qquad \text{for every coordinate-symmetric } X.$$

When $s_2(n) = 2$, we have $v_2\!\left(\binom{2n-1}{n-1}\right) = 1$, so $2 \mid \mathrm{CT}(A \cdot X)$ for every symmetric $X$.

### Step 5. Gap-free binary-digit induction (`BalancedGrid/Core.lean`)

Suppose $2 \mid \mathrm{CT}(A \cdot X)$ for every coordinate-symmetric $X$. We prove simultaneously by strong induction on $m$:

- **(C0)**: $2^{s_2(r)} \mid \mathrm{CT}(A^r)$ for all $r$.
- **(C1)**: For all $k \ge 0$, $q \ge 1$, $0 \le r < 2^k$, and every coordinate-symmetric $G$,
  $$2^{s_2(r) + 1} \mid \mathrm{CT}\!\left(G\langle 2^k \rangle \cdot A^{2^k q + r}\right).$$

Both assertions are proved together in `main_all` by unfolding $A^{2^k q}$ using the Frobenius folding identity (Step 2), factoring dilated lower terms via truncation (Step 3), and harvesting one factor of $2$ from Step 4 whenever a symmetric factor multiplies $A$.

### Step 6. Exact 2-adic valuation (`BalancedGrid/Core.lean`, `BalancedGrid/Main.lean`)

For any $m \ge 1$, write $m = 2^e + r$ with $0 \le r < 2^e$ (so $s_2(m) = s_2(r) + 1$). Expanding $A^{2^e} = E^{2^e} \bar{E}^{2^e}$ via repeated Frobenius folding gives:
- The leading dilated term $A\langle 2^e \rangle \cdot A^r$, whose constant term is $\mathrm{CT}(A)\,\mathrm{CT}(A^r)$ by Step 3;
- Cross terms that pair reciprocally in the form $Z + \bar{Z}$ (contributing an extra factor of $2$, because $\mathrm{CT}(Z) = \mathrm{CT}(\bar{Z})$);
- Higher-order $K_i$-terms carrying explicit 2-powers from Step 2 and extra divisibility from (C1).

Combining these yields the exact congruence (`top_cong`):

$$\mathrm{CT}(A^{2^e + r}) \equiv \mathrm{CT}(A) \cdot \mathrm{CT}(A^r) \pmod{2^{s_2(r) + 2}}.$$

Since $v_2(\mathrm{CT}(A)) = 1$ and (by induction on $r$) $v_2(\mathrm{CT}(A^r)) = s_2(r)$, the right-hand side has exact 2-adic valuation $1 + s_2(r) = s_2(m) < s_2(r) + 2$. Hence $v_2(\mathrm{CT}(A^m)) = s_2(m)$ (`exact1`), and multiplying by $\binom{2m}{m}$ gives

$$v_2(B(m, n)) = s_2(m) + s_2(m) = 2\, s_2(m) \qquad \text{when } s_2(n) = 2.$$

For $s_2(n) = 1$, the same folding modulo $2$ gives $\mathrm{CT}(A^m) \equiv \mathrm{CT}(A)\,\mathrm{CT}(A^r) \equiv 1 \pmod 2$ (`exact0`), recovering $v_2(B(m, n)) = s_2(m)$. Applying transpose symmetry $B(m, n) = B(n, m)$ completes `bhattacharya_s2_le_two` and `bhattacharya_two_pow` for all $b < a$ and all $n \ge 0$, with zero gap restriction.

---

## 3. Part II: General $h$-Term Sparse Binary-Exponent Theorem (Lemma G and Theorem S)

The library also includes the complete axiom-free formalization of the rotation-orbit method (`BalancedGrid/Norm.lean`, `BalancedGrid/Pow2.lean`, `BalancedGrid/Sparse.lean`), which covers sparse binary expansions of arbitrary digit sum $h = s_2(m) \ge 3$:

1. **First-column normalization (`BalancedGrid/Norm.lean`)**: Fixing the first column to $1^n 0^n$ yields $B(M+1, n) = \binom{2n}{n}\, D(M+1, n)$.
2. **Power-of-two case (`BalancedGrid/Pow2.lean`)**: Applying the involution $x \mathbin{\Vert} y \mapsto \bar{y} \mathbin{\Vert} \bar{x}$ simultaneously to all columns shows that $D(2^k, n)$ has the same parity as the fixed-point count $E_1(2^k)^n$, which is odd. Together with Kummer's theorem, this proves $v_2(B(2^k, n)) = s_2(n)$ (`bhattacharya_pow2`).
3. **Gap congruence lemma (`lemmaG` / `lemma_gap` in `BalancedGrid/Sparse.lean`)**: Acting by cyclic rotations of the block of $2^{c+2+d}$ columns partitions non-square column words into free orbits whose sizes are divisible by powers of $2$ (`BalancedGrid/Orbit.lean`). Iterating $c+1$ halvings isolates the square-word locus and gives, for all $1 \le M'' < 2^{c+1}$ and $c, d, n \ge 0$:
   $$B(2^{c+1+d} + M'', n) = B(2^d, n)\, B(M'', n) + 2^{d+2}\binom{2n}{n} C \qquad \text{for some } C \in \mathbb{N}.$$
   *Sharpness remark*: The uniform congruence modulus $2^{d+2}\binom{2n}{n}$ is tight when $s_2(n) = 1$ and $s_2(M'') = 1$ (where the gap threshold reduces to $a > b$); tightness in that regime does not imply an obstruction for small gaps when $s_2(n) \ge 2$, and indeed Part I eliminates the gap requirement altogether when $s_2(m) = 2$.
4. **Theorem S (`thmS` / `bhattacharya_sparse`)**: Peeling off the top binary term via Lemma G, the main product has 2-adic valuation $h\, s_2(n)$ while the error term has valuation at least $d + 2 + s_2(n)$. Whenever $d + 1 \ge (h - 1)\, s_2(n)$, the main term strictly dominates; induction on $h$ yields:
   - If $m = \sum_{i=0}^{h-1} 2^{e_i}$ with $e_0 > \dots > e_{h-1}$ and $e_i - e_{i+1} \ge (h - 1 - i)\, s_2(n)$ for all $0 \le i < h - 1$, then $v_2(B(m, n)) = h\, s_2(n)$.
   - In particular (`bhattacharya_three_pow`), for $m = 2^a + 2^b + 2^c$ with $b - c \ge s_2(n)$ and $a - b \ge 2\, s_2(n)$, $v_2(B(m, n)) = 3\, s_2(n)$.

---

## 4. Exact Scope Comparison and Remaining Open Boundary

1. **Relation to Beluhov (ECA 2026, arXiv:2504.21451)**:
   - Beluhov's Theorem 1.1 and Theorem 1.2 prove the conjecture for $m = 2^k$ and $m = 2^k + 1$ (and by symmetry $n = 2^k, 2^k + 1$).
   - Beluhov's Proposition 3.1 (arXiv v1 Proposition 1), combined with transpose symmetry, covers sparse $h$-term $m$ where every adjacent exponent gap satisfies $e_i - e_{i+1} \ge h\, s_2(n) + 1$ (for instance, $(258, 7)$ already lies in Proposition 3.1).
   - Theorem S (`bhattacharya_sparse`) strictly lowers the gap threshold from $h\, s_2(n) + 1$ to $(h - 1 - i)\, s_2(n)$ (for $h = 2$: from $2 s_2(n) + 1$ to $s_2(n)$; relative to the closure of Beluhov's Theorems 1.1, 1.2, Proposition 3.1, and repeated Lemma 3.1, the minimal new cells under Theorem S are $(10, 6)$ for $h = 2$ and $(69, 6)$ for $h = 3$, while $(18, 7)$ is an additional $h = 2$ example directly checked numerically in `verify.py` via $B(18, 7) \equiv 64 \pmod{512}$, $v_2 = 6$). Because $(10, 6)$, $(18, 7)$, and $(69, 6)$ all satisfy $\min(s_2(m), s_2(n)) = 2$, they also fall under Part I; the smallest cell covered by Theorem S alone (with $s_2(m), s_2(n) \ge 3$, outside both Part I and Beluhov's Proposition 3.1) is $(521, 7)$, where $521 = 2^9 + 2^3 + 1$.
   - Part I (`bhattacharya_two_pow`, `bhattacharya_s2_le_two`) removes the gap restriction completely for all $s_2(m) \le 2$ or $s_2(n) \le 2$, settling every small-gap two-term family including the entire infinite column $m = 6$ (Beluhov, Section 9).
2. **Remaining open region**:
   - The conjecture remains open as a general statement for infinite families with $s_2(m) \ge 3$ and $s_2(n) \ge 3$ such that **neither $(m, n)$ nor its transpose $(n, m)$** satisfies Theorem S — in particular, the smallest unresolved infinite column is $m = 7$ (by contrast, pairs such as $(6, 69)$ are covered both by transpose symmetry from $(69, 6)$ under Theorem S and directly by `bhattacharya_s2_le_two`).
   - The minimal pair outside the hypotheses of the theorems in this release (`s_2(m) <= 2 or s_2(n) <= 2` and Theorem S) is $(m, n) = (7, 7)$ (formally recorded as outside `s_2(m) <= 2 or s_2(n) <= 2` in `scope_boundary_6_7_vs_7_7`). This single cell is already known numerically: $B(7, 7)$ and $v_2(B(7, 7)) = 9$ are verified in OEIS A058527, A172559, and Beluhov (Section 1, checking $m = 7, n \le 30$); what remains open is the infinite column $m = 7$ and the general regime $s_2(m), s_2(n) \ge 3$.

---

## 5. Axiom-Free Formalization Architecture and Module Map

To keep `#print axioms` strictly empty (`[]`) with no dependence on `propext`, `Classical.choice`, `Quot.sound`, or Mathlib:
- Custom arithmetic reflection tactics (`nring`, `lin`) in `BalancedGrid/Arith.lean` normalize natural-number polynomial identities and linear inequalities via kernel `decide`, avoiding `omega` and `simp` lemmas that introduce `propext`.
- `set_option genInjectivity false` is used on `PE` so Lean does not auto-generate `propext`-using `injEq` theorems.
- Laurent monomials in `BalancedGrid/Poly.lean` are encoded constructively as pairs `(u, v)` of natural-number exponent vectors with constant-term extraction `u = v`, avoiding integers, subtraction, quotients, and function extensionality.

| Module | Namespace | Key Definitions / Theorems | Mathematical Role |
|---|---|---|---|
| `BalancedGrid/Arith.lean` | `BalancedGrid.Base` | `nring`, `lin`, `ring_core`, `lin_core`, `add_left_cancel` | Axiom-free $\mathbb{N}$ arithmetic and reflection tactics |
| `BalancedGrid/List.lean` | `BalancedGrid.Base` | `nodup_cons_iff`, `length_eq_of_mem_iff`, `nodup_map`, `mem_filter_iff` | Constructive list theory and cardinality bijections |
| `BalancedGrid/Choose.lean` | `BalancedGrid.Base` | `choose`, `choose_succ`, factorial identities | Binomial coefficients |
| `BalancedGrid/Sum.lean` | `BalancedGrid` | `lsum`, `ind`, `lsum_congr`, `lsum_mul` | Finite list summation |
| `BalancedGrid/Words.lean` | `BalancedGrid` | `words`, `lsum_words_succ`, `nodup_words` | Fixed-length word enumeration |
| `BalancedGrid/Orbit.lean` | `BalancedGrid` | `free_div`, `rot_iter` | Free cyclic rotation orbits and 2-power divisibility |
| `BalancedGrid/Val.lean` | `BalancedGrid` | `s2`, `V2`, `V2_mul`, `V2_dvd`, `V2_not_dvd`, `kummer` | Binary digit sum, 2-adic valuation, Kummer's theorem |
| `BalancedGrid/Vec.lean` | `BalancedGrid` | `kap`, `bv`, `vadd`, `cntT`, `force_vec` | Column-word row-sum vectors |
| `BalancedGrid/Defs.lean` | `BalancedGrid` | `B`, `cols`, `D`, `B_eq_lsum`, `length_cols` | Concrete balanced grid count $B(m, n)$ and sum bridge |
| `BalancedGrid/Norm.lean` | `BalancedGrid` | First-column normalization | $B(M+1, n) = \binom{2n}{n} D(M+1, n)$ |
| `BalancedGrid/Pow2.lean` | `BalancedGrid` | `thm1` | Oddness of $D(2^k, n)$ and $v_2(B(2^k, n)) = s_2(n)$ |
| `BalancedGrid/Sparse.lean` | `BalancedGrid` | `lemmaG`, `Sparse`, `msum`, `thmS` | Lemma G and general $h$-term Theorem S |
| `BalancedGrid/Poly.lean` | `BalancedGrid.SmallGap` | `ct`, `dilP`, `mulP`, `barP` | Nat-pair Laurent polynomials and exponent dilation |
| `BalancedGrid/Frob.lean` | `BalancedGrid.SmallGap` | `sq_step`, `sy_Kf` | Iterated Frobenius folding and coordinate symmetry |
| `BalancedGrid/Core.lean` | `BalancedGrid.SmallGap` | `ct_cut`, `main_all`, `top_cong`, `exact0`, `exact1` | Constant-term truncation and gap-free binary-digit induction |
| `BalancedGrid/Bridge.lean` | `BalancedGrid.SmallGap` | `B_ct`, `ct_Ab`, `ct_Ab_dv`, `V2_half` | $B(m, n) = \binom{2m}{m}\mathrm{CT}(A^m)$ and symmetry divisibility |
| `BalancedGrid/Symm.lean` | `BalancedGrid.Symm` | `IsBal`, `b1_count`, `b2_exists`, `c1_symm` | Entry-wise balanced matrices and transpose symmetry $B(m, n) = B(n, m)$ |
| `BalancedGrid/Main.lean` | `BalancedGrid` | `bhattacharya_two_pow`, `bhattacharya_s2_le_two`, `bhattacharya_sparse`, `bhattacharya_three_pow`, `lemma_gap`, `bhattacharya_pow2`, `B_symm` | Unified theorem exports |
| `BalancedGrid/PublicTheorem.lean` | `BalancedGrid` | `IsBalancedGrid`, `EnumeratesBalancedGrids`, `exists_balanced_grid_enumeration`, `balanced_grid_count_eq_B`, `V2_iff_dvd`, `s2_unique`, `bhattacharya_two_pow_independent`, `bhattacharya_s2_le_two_independent` | Definition-transparent public entry point |
| `BalancedGrid.lean` | (root) | `import BalancedGrid.PublicTheorem` | Top-level library entrypoint |
