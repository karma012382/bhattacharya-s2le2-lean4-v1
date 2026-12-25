import BalancedGrid.Sparse
import BalancedGrid.Bridge
import BalancedGrid.Symm

/-!
# BalancedGrid.Main: Unified Axiom-Free Theorems on Balanced Grid Colorings

This module collects the complete axiom-free theorems for the 2-adic valuation of
`B m n`, the number of balanced `2m × 2n` black/white grid colorings (equivalently
`2n × 2m` binary matrices with `m` ones per row and `n` ones per column; transpose
symmetry `B m n = B n m` is proved in `BalancedGrid.Symm`).

Main results proved with zero axioms (`#print axioms` reports no axioms):

* `bhattacharya_two_pow`      : For all `b < a` and all `n`, `v_2(B(2^a + 2^b, n)) = 2 * s_2(n)`.
* `bhattacharya_two_pow_dvd`  : Divisibility form `2^(2 * s_2(n)) ∣ B(2^a + 2^b, n)` and non-divisibility by the next power.
* `bhattacharya_s2_eq_two`    : If `s_2(m) = 2`, then for all `n`, `v_2(B(m, n)) = 2 * s_2(n)`.
* `bhattacharya_s2_le_two`    : If `s_2(m) ≤ 2` or `s_2(n) ≤ 2`, then `v_2(B(m, n)) = s_2(m) * s_2(n)`.
* `bhattacharya_s2_le_two_dvd`: Divisibility form of `bhattacharya_s2_le_two`.
* `bhattacharya_col6`         : The column `m = 6` for all `n` (smallest open column in Beluhov, ECA 2026, Section 9).
* `bhattacharya_6_7`          : Concrete cell `v_2(B(6, 7)) = 6`.
* `bhattacharya_pow2`         : `v_2(B(2^k, n)) = s_2(n)` for all `k, n`.
* `lemma_gap`                 : Gap congruence `B(2^(c+1+d) + M'', n) = B(2^d, n) * B(M'', n) + 2^(d+2) * C(2n, n) * C`.
* `bhattacharya_sparse`       : General `h`-term sparse binary-exponent theorem (Theorem S).
* `bhattacharya_three_pow`    : Sparse 3-term family `m = 2^a + 2^b + 2^c`.
-/

namespace BalancedGrid
open BalancedGrid.Base BalancedGrid.SmallGap BalancedGrid.Symm

/-- Transpose symmetry of balanced grid counts: `B m n = B n m`. -/
theorem B_symm (m n : Nat) : B m n = B n m := c1_symm m n

/-! ## Gap-free proof for `s_2(n) ≤ 2` and `s_2(m) ≤ 2` -/

/-- If `s_2(n) = 2`, then for every `m`, `v_2(B(m, n)) = 2 * s_2(m)`. -/
theorem bhattacharya_n_eq_two : ∀ (m n : Nat), s2 n = 2 → V2 (B m n) (2 * s2 m)
  | _, 0, h => Nat.noConfusion h
  | m, n' + 1, h => by
    have hE := sy_Ep (2 * n' + 1) n'
    have ha : V2 (choose (2 * n' + 1) n') 1 := V2_half n' 1 h
    have h1 := exact1 hE (bd_Ab _ _) (fun X hX => dv_trans (V2_dvd ha) (ct_Ab_dv _ _ X hX))
      (by rw [ct_Ab]; exact ha) (m + 1) m (Nat.lt_succ_self m)
    rw [B_ct, Nat.two_mul (s2 m)]
    exact V2_mul (kummer m) h1

/-- If `s_2(n) = 1`, then for every `m`, `v_2(B(m, n)) = s_2(m)`. -/
theorem bhattacharya_n_eq_one : ∀ (m n : Nat), s2 n = 1 → V2 (B m n) (s2 m)
  | _, 0, h => Nat.noConfusion h
  | m, n' + 1, h => by
    have ha : V2 (choose (2 * n' + 1) n') 0 := V2_half n' 0 h
    have h1 := exact0 (sy_Ep (2 * n' + 1) n') (bd_Ab _ _) (by rw [ct_Ab]; exact ha) (m + 1) m (Nat.lt_succ_self m)
    rw [B_ct]
    exact V2_mul (kummer m) h1

theorem B_zero_right (m : Nat) : B m 0 = 1 := by
  rw [B_eq_lsum]
  have h : ∀ L : Nat, lsum (words (cols 0) L) (fun A => ind (decide (kap (2 * 0) A = rep (2 * 0) m))) = 1 := by
    intro L
    have h1 : ∀ A, A ∈ words (cols 0) L → ind (decide (kap (2 * 0) A = rep (2 * 0) m)) = 1 := fun A hA =>
      ind_dec_true (show kap (2 * 0) A = rep (2 * 0) m from
        (eq_nil_of_length (length_kap (2 * 0) A (colsLen_of_words (n := 0) hA))).trans rfl)
    rw [lsum_congr _ (g := fun _ => 1) h1, lsum_const, Nat.mul_one]
    clear h1
    induction L with
    | zero => rfl
    | succ L ih =>
      have e := lsum_words_succ (cols 0) L (fun _ => 1)
      rw [lsum_const, lsum_congr _ (g := fun _ => 1) (fun _ _ => by rw [lsum_const, ih]), lsum_const, Nat.mul_one,
        Nat.mul_one] at e
      rw [e]; rfl
  exact h (2 * m)

theorem s2_pos_of_pos {n : Nat} (h : 0 < n) : 0 < s2 n := by
  have ⟨e, r, hn, hr⟩ := top_bit n h
  rw [hn, s2_split e 1 r hr]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_right (s2 1) (s2 r))

theorem bhattacharya_n_le_two (m n : Nat) (h : s2 n ≤ 2) : V2 (B m n) (s2 m * s2 n) := by
  cases Nat.eq_or_lt_of_le h with
  | inl h2 => rw [h2, Nat.mul_comm]; exact bhattacharya_n_eq_two m n h2
  | inr h1 =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h1) with
    | inl h1 => rw [h1, Nat.mul_one]; exact bhattacharya_n_eq_one m n h1
    | inr h0 =>
      cases Nat.eq_or_lt_of_le (Nat.zero_le n) with
      | inl e => rw [← e, B_zero_right]; exact V2_odd 0
      | inr hp => exact absurd (Nat.lt_of_lt_of_le (s2_pos_of_pos hp) (Nat.le_of_succ_le_succ h0)) (Nat.lt_irrefl 0)

/-- Main theorem (full `s_2 ≤ 2` regime): if `s_2(m) ≤ 2` or `s_2(n) ≤ 2`, then
`v_2(B(m, n)) = s_2(m) * s_2(n)`. -/
theorem bhattacharya_s2_le_two (m n : Nat) (h : s2 m ≤ 2 ∨ s2 n ≤ 2) : V2 (B m n) (s2 m * s2 n) := by
  cases h with
  | inr h => exact bhattacharya_n_le_two m n h
  | inl h => rw [B_symm m n, Nat.mul_comm]; exact bhattacharya_n_le_two n m h

/-- Divisibility formulation of `bhattacharya_s2_le_two`. -/
theorem bhattacharya_s2_le_two_dvd (m n : Nat) (h : s2 m ≤ 2 ∨ s2 n ≤ 2) :
    2 ^ (s2 m * s2 n) ∣ B m n ∧ ¬ 2 ^ (s2 m * s2 n + 1) ∣ B m n :=
  ⟨V2_dvd (bhattacharya_s2_le_two m n h), fun hd => V2_not_dvd (bhattacharya_s2_le_two m n h) hd⟩

/-- If `s_2(m) = 2`, then for all `n`, `v_2(B(m, n)) = 2 * s_2(n)`. -/
theorem bhattacharya_s2_eq_two (m n : Nat) (h : s2 m = 2) : V2 (B m n) (2 * s2 n) := by
  rw [B_symm m n]; exact bhattacharya_n_eq_two n m h

theorem s2_two_pow (a b : Nat) (h : b < a) : s2 (2 ^ a + 2 ^ b) = 2 := by
  have hlt : 2 ^ b < 2 ^ a := by
    have h2 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (Nat.succ_pos 1) h
    have h3 : 2 ^ b < 2 ^ b * 2 := by
      have h4 := pow2_pos b
      lin [2 ^ b] using h4
    exact Nat.lt_of_lt_of_le h3 h2
  have h1 := s2_split a 1 (2 ^ b) hlt
  rw [Nat.mul_one] at h1
  rw [h1, s2_pow2]; rfl

/-- Main theorem (two-term binary expansion, no gap restriction):
for all `b < a` and all `n`, `v_2(B(2^a + 2^b, n)) = 2 * s_2(n)`. -/
theorem bhattacharya_two_pow (a b n : Nat) (h : b < a) : V2 (B (2 ^ a + 2 ^ b) n) (2 * s2 n) :=
  bhattacharya_s2_eq_two _ n (s2_two_pow a b h)

/-- Divisibility formulation of `bhattacharya_two_pow`. -/
theorem bhattacharya_two_pow_dvd (a b n : Nat) (h : b < a) :
    2 ^ (2 * s2 n) ∣ B (2 ^ a + 2 ^ b) n ∧ ¬ 2 ^ (2 * s2 n + 1) ∣ B (2 ^ a + 2 ^ b) n :=
  ⟨V2_dvd (bhattacharya_two_pow a b n h), fun hd => V2_not_dvd (bhattacharya_two_pow a b n h) hd⟩

/-- Column `m = 6 = 2^2 + 2^1` for all `n`. -/
theorem bhattacharya_col6 (n : Nat) : V2 (B 6 n) (2 * s2 n) :=
  bhattacharya_two_pow 2 1 n (Nat.lt_succ_self 1)

/-- Concrete small-gap cell `(6, 7)`: `v_2(B(6, 7)) = 6`. -/
theorem bhattacharya_6_7 : V2 (B 6 7) 6 := bhattacharya_col6 7

/-! ## General sparse-exponent theorems (Lemma G and Theorem S) -/

/-- Power-of-two case: `v_2(B(2^k, n)) = s_2(n)` for all `k, n`. -/
theorem bhattacharya_pow2 (k n : Nat) : V2 (B (2 ^ k) n) (s2 n) := thm1 k n

/-- Gap congruence lemma (Lemma G). -/
theorem lemma_gap (c d M0 n : Nat) (hM : M0 + 1 < 2 ^ (c + 1)) :
    ∃ C, B (2 ^ (c + 1 + d) + (M0 + 1)) n =
      B (2 ^ d) n * B (M0 + 1) n + 2 ^ (d + 2) * choose (2 * n) n * C :=
  lemmaG c d M0 n hM

/-- General `h`-term sparse binary-exponent theorem (Theorem S). -/
theorem bhattacharya_sparse (n : Nat) (es : List Nat) (h : Sparse (s2 n) es) :
    V2 (B (msum es) n) (s2 (msum es) * s2 n) := by
  cases es with
  | nil => exact absurd h (fun h => h)
  | cons e es =>
    rw [s2_msum (s2 n) es e h]
    exact thmS n (e :: es) h

/-- Sparse 3-term binary expansion: `m = 2^a + 2^b + 2^c` with `b - c ≥ s_2(n)` and `a - b ≥ 2 * s_2(n)`. -/
theorem bhattacharya_three_pow (a b c n : Nat)
    (hcb : c < b) (hba : b < a) (h1 : s2 n + c ≤ b) (h2 : 2 * s2 n + b ≤ a) :
    V2 (B (2 ^ a + 2 ^ b + 2 ^ c) n) (3 * s2 n) ∧ s2 (2 ^ a + 2 ^ b + 2 ^ c) = 3 := by
  have hS : Sparse (s2 n) [a, b, c] := ⟨hba, by
    show (1 + 1) * s2 n + b ≤ a
    exact h2, ⟨hcb, by
      show (0 + 1) * s2 n + c ≤ b
      rw [Nat.zero_add, Nat.one_mul]; exact h1, trivial⟩⟩
  have hv := thmS n [a, b, c] hS
  have hs := s2_msum (s2 n) [b, c] a hS
  have e : msum [a, b, c] = 2 ^ a + 2 ^ b + 2 ^ c := by
    show 2 ^ a + (2 ^ b + (2 ^ c + 0)) = _
    rw [Nat.add_zero, Nat.add_assoc]
  rw [e] at hv hs
  exact ⟨hv, hs⟩

/-! ## Small sanity values confirming non-vacuity of `B` -/

theorem B_0_0 : B 0 0 = 1 := by decide
theorem B_1_1 : B 1 1 = 2 := by decide
theorem B_2_1 : B 2 1 = 6 := by decide
theorem B_1_2 : B 1 2 = 6 := by decide

end BalancedGrid
