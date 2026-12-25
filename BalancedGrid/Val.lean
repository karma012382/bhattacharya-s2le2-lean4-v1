import BalancedGrid.Orbit

/-!
# BalancedGrid.Val: Binary digit sum (`s2`), exact 2-adic valuation predicate (`V2`), and Kummer's theorem `v_2(C(2n, n)) = s_2(n)` (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => half n + 1

def par : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => par n

theorem half_par : ∀ n : Nat, n = 2 * half n + par n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h := half_par n
    show n + 2 = 2 * (half n + 1) + par n
    exact Nat.le_antisymm (by lin [n, half n, par n] using h) (by lin [n, half n, par n] using h.symm)

theorem par_le : ∀ n : Nat, par n ≤ 1
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_refl 1
  | n + 2 => par_le n

theorem half_double : ∀ k : Nat, half (2 * k) = k
  | 0 => rfl
  | k + 1 => by show half (2 * k) + 1 = k + 1; rw [half_double k]

theorem par_double : ∀ k : Nat, par (2 * k) = 0
  | 0 => rfl
  | k + 1 => par_double k

theorem half_double1 : ∀ k : Nat, half (2 * k + 1) = k
  | 0 => rfl
  | k + 1 => by show half (2 * k + 1) + 1 = k + 1; rw [half_double1 k]

theorem par_double1 : ∀ k : Nat, par (2 * k + 1) = 1
  | 0 => rfl
  | k + 1 => par_double1 k

theorem half_le (n : Nat) : half n ≤ n := by
  have h := half_par n
  lin [n, half n, par n] using h.symm

theorem half_lt' {n : Nat} (hn : 0 < n) : half n < n := by
  have h := half_par n
  cases Nat.lt_or_ge (half n) n with
  | inl hl => exact hl
  | inr hg => exact absurd hn (by intro h0; lin [n, half n, par n] using h.symm, hg, hg, h0)

def s2f : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => par n + s2f k (half n)

def s2 (n : Nat) : Nat := s2f n n

theorem s2f_zero : ∀ k : Nat, s2f k 0 = 0
  | 0 => rfl
  | k + 1 => by show 0 + s2f k 0 = 0; rw [s2f_zero k]

theorem s2f_fuel : ∀ (k k' n : Nat), n ≤ k → n ≤ k' → s2f k n = s2f k' n
  | 0, k', n, h, _ => by
    have e : n = 0 := Nat.le_antisymm h (Nat.zero_le n)
    rw [e, s2f_zero, s2f_zero]
  | k + 1, 0, n, _, h => by
    have e : n = 0 := Nat.le_antisymm h (Nat.zero_le n)
    rw [e, s2f_zero, s2f_zero]
  | k + 1, k' + 1, n, h, h' => by
    show par n + s2f k (half n) = par n + s2f k' (half n)
    have hk : half n ≤ k ∧ half n ≤ k' := by
      cases n with
      | zero => exact ⟨Nat.zero_le k, Nat.zero_le k'⟩
      | succ m =>
        have hl := half_lt' (Nat.succ_pos m)
        exact ⟨Nat.le_of_succ_le_succ (Nat.le_trans hl h), Nat.le_of_succ_le_succ (Nat.le_trans hl h')⟩
    rw [s2f_fuel k k' (half n) hk.1 hk.2]

theorem s2_rec (n : Nat) : s2 n = par n + s2 (half n) := by
  cases n with
  | zero => rfl
  | succ m =>
    show par (m + 1) + s2f m (half (m + 1)) = par (m + 1) + s2f (half (m + 1)) (half (m + 1))
    have hl := half_lt' (Nat.succ_pos m)
    rw [s2f_fuel m (half (m + 1)) (half (m + 1)) (Nat.le_of_succ_le_succ hl) (Nat.le_refl _)]

theorem s2_double (k : Nat) : s2 (2 * k) = s2 k := by
  rw [s2_rec, half_double, par_double, Nat.zero_add]

theorem s2_double1 (k : Nat) : s2 (2 * k + 1) = s2 k + 1 := by
  rw [s2_rec, half_double1, par_double1, Nat.add_comm]

theorem s2_pow2 : ∀ k : Nat, s2 (2 ^ k) = 1
  | 0 => rfl
  | k + 1 => by
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.mul_comm _ _
    rw [e, s2_double, s2_pow2 k]

def V2 (x e : Nat) : Prop := ∃ q, x = 2 ^ e * (2 * q + 1)

theorem odd_ne_even (q m : Nat) : 2 * q + 1 ≠ 2 * m := by
  intro h
  cases Nat.lt_or_ge q m with
  | inl hl => lin [q, m] using h.symm, hl, hl
  | inr hg =>
    have h2 := Nat.mul_le_mul_left 2 hg
    lin [q, m] using h, h2

theorem pow2_pos' (e : Nat) : 0 < 2 ^ e := pow2_pos e

theorem V2_pos {x e : Nat} (h : V2 x e) : 0 < x := by
  have ⟨q, hq⟩ := h
  rw [hq]
  have h1 := pow2_pos e
  have h2 : 1 ≤ 2 * q + 1 := Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.le_trans h2 (by
    have h3 := Nat.mul_le_mul_right (2 * q + 1) h1
    rw [Nat.one_mul] at h3
    exact h3)

theorem V2_odd (q : Nat) : V2 (2 * q + 1) 0 := ⟨q, (Nat.one_mul _).symm⟩

theorem V2_pow2 (e : Nat) : V2 (2 ^ e) e := ⟨0, (Nat.mul_one _).symm⟩

theorem V2_mul {a b e f : Nat} (ha : V2 a e) (hb : V2 b f) : V2 (a * b) (e + f) := by
  have ⟨q, hq⟩ := ha
  have ⟨r, hr⟩ := hb
  refine ⟨2 * q * r + q + r, ?_⟩
  rw [hq, hr, pow2_add]
  nring [2 ^ e, 2 ^ f, q, r]

theorem V2_add_high {b e k : Nat} (hb : V2 b e) (hk : e < k) (c : Nat) : V2 (b + 2 ^ k * c) e := by
  have ⟨q, hq⟩ := hb
  have ⟨d, hd⟩ := Nat.le.dest hk
  refine ⟨q + 2 ^ d * c, ?_⟩
  rw [hq, ← hd]
  have e1 : 2 ^ (e + 1 + d) = 2 ^ e * 2 * 2 ^ d := by rw [pow2_add]; rfl
  rw [e1]
  nring [2 ^ e, 2 ^ d, q, c]

theorem V2_unique_lt {x e f : Nat} (he : V2 x e) (hf : V2 x f) (hl : e < f) : False := by
  have ⟨q, hq⟩ := he
  have ⟨r, hr⟩ := hf
  have ⟨d, hd⟩ := Nat.le.dest hl
  rw [← hd] at hr
  have e1 : 2 ^ (e + 1 + d) * (2 * r + 1) = 2 ^ e * (2 * (2 ^ d * (2 * r + 1))) := by
    rw [pow2_add]
    show 2 ^ e * 2 * 2 ^ d * (2 * r + 1) = _
    nring [2 ^ e, 2 ^ d, r]
  rw [e1, hq] at hr
  exact odd_ne_even q _ (Nat.eq_of_mul_eq_mul_left (pow2_pos' e) hr)

theorem V2_unique {x e f : Nat} (he : V2 x e) (hf : V2 x f) : e = f := by
  cases Nat.lt_or_ge e f with
  | inl hl => exact absurd (V2_unique_lt he hf hl) (fun h => h)
  | inr hg =>
    cases Nat.eq_or_lt_of_le hg with
    | inl e1 => exact e1.symm
    | inr hl => exact absurd (V2_unique_lt hf he hl) (fun h => h)

theorem V2_exists : ∀ (N x : Nat), x ≤ N → 0 < x → ∃ e, V2 x e
  | 0, _, h, h0 => absurd (Nat.le_trans h0 h) (Nat.not_succ_le_zero 0)
  | N + 1, x, h, h0 => by
    have hp := half_par x
    cases Nat.eq_or_lt_of_le (par_le x) with
    | inl p1 => exact ⟨0, ⟨half x, by rw [Nat.one_mul]; rw [p1] at hp; exact hp⟩⟩
    | inr p0 =>
      have p0' : par x = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ p0) (Nat.zero_le _)
      rw [p0', Nat.add_zero] at hp
      have hpos : 0 < half x := by
        cases Nat.lt_or_ge 0 (half x) with
        | inl h1 => exact h1
        | inr h1 =>
          have h2 : half x = 0 := Nat.le_antisymm h1 (Nat.zero_le _)
          rw [h2] at hp
          rw [hp] at h0
          exact absurd h0 (Nat.lt_irrefl 0)
      have hlt := half_lt' h0
      have ⟨e, q, hq⟩ := V2_exists N (half x) (Nat.le_of_succ_le_succ (Nat.le_trans hlt h)) hpos
      refine ⟨e + 1, q, ?_⟩
      rw [hp, hq]
      show 2 * (2 ^ e * (2 * q + 1)) = 2 ^ e * 2 * (2 * q + 1)
      nring [2 ^ e, q]

theorem V2_cancel {a b e f : Nat} (hab : V2 (a * b) (e + f)) (ha : V2 a e) : V2 b f := by
  have hb : 0 < b := by
    cases Nat.lt_or_ge 0 b with
    | inl h => exact h
    | inr h =>
      have e0 : b = 0 := Nat.le_antisymm h (Nat.zero_le _)
      have hp := V2_pos hab
      rw [e0, Nat.mul_zero] at hp
      exact absurd hp (Nat.lt_irrefl 0)
  have ⟨f', hf'⟩ := V2_exists b b (Nat.le_refl b) hb
  have h2 := V2_unique hab (V2_mul ha hf')
  have h3 : f = f' := add_left_cancel h2
  rw [h3]; exact hf'

theorem V2_dvd {x e : Nat} (h : V2 x e) : ∃ c, x = 2 ^ e * c := by
  have ⟨q, hq⟩ := h
  exact ⟨2 * q + 1, hq⟩

theorem V2_not_dvd {x e : Nat} (h : V2 x e) : ¬ ∃ c, x = 2 ^ (e + 1) * c := by
  intro ⟨c, hc⟩
  have ⟨q, hq⟩ := h
  rw [hq] at hc
  have e1 : 2 ^ (e + 1) * c = 2 ^ e * (2 * c) := by
    show 2 ^ e * 2 * c = _
    nring [2 ^ e, c]
  rw [e1] at hc
  exact odd_ne_even q c (Nat.eq_of_mul_eq_mul_left (pow2_pos' e) hc)

theorem V2_pow_odd {x : Nat} (h : V2 x 0) : ∀ n : Nat, V2 (x ^ n) 0
  | 0 => V2_odd 0
  | n + 1 => V2_mul (V2_pow_odd h n) h

theorem V2_of_double {x : Nat} (h : V2 (2 * x) 1) : V2 x 0 := by
  have ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [Nat.one_mul]
  exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 from Nat.succ_pos 1) hq

def dfo : Nat → Nat
  | 0 => 1
  | n + 1 => (2 * n + 1) * dfo n

theorem V2_dfo : ∀ n : Nat, V2 (dfo n) 0
  | 0 => V2_odd 0
  | n + 1 => V2_mul (V2_odd n) (V2_dfo n)

theorem fact_double : ∀ n : Nat, fact (2 * n) = 2 ^ n * fact n * dfo n
  | 0 => rfl
  | n + 1 => by
    show (2 * n + 1 + 1) * ((2 * n + 1) * fact (2 * n))
      = 2 ^ n * 2 * ((n + 1) * fact n) * ((2 * n + 1) * dfo n)
    rw [fact_double n]
    nring [n, 2 ^ n, fact n, dfo n]

theorem legendre_even (h : Nat) (e : Nat) (he : V2 (fact h) e) (hs : e + s2 h = h) :
    V2 (fact (2 * h)) (h + e + 0) ∧ (h + e + 0) + s2 (2 * h) = 2 * h := by
  refine ⟨?_, ?_⟩
  · rw [fact_double]
    exact V2_mul (V2_mul (V2_pow2 h) he) (V2_dfo h)
  · rw [s2_double, Nat.add_zero, Nat.add_assoc, hs]
    nring [h]

theorem legendre : ∀ (N n : Nat), n ≤ N → ∃ e, V2 (fact n) e ∧ e + s2 n = n
  | 0, n, hn => by
    have e0 : n = 0 := Nat.le_antisymm hn (Nat.zero_le n)
    rw [e0]
    exact ⟨0, V2_odd 0, rfl⟩
  | N + 1, n, hn => by
    have hp := half_par n
    cases n with
    | zero => exact ⟨0, V2_odd 0, rfl⟩
    | succ m =>
      have hlt := half_lt' (Nat.succ_pos m)
      have ⟨e, he, hs⟩ := legendre N (half (m + 1)) (Nat.le_of_succ_le_succ (Nat.le_trans hlt hn))
      have hev := legendre_even (half (m + 1)) e he hs
      generalize hv : half (m + 1) = v at hp hev
      cases Nat.eq_or_lt_of_le (par_le (m + 1)) with
      | inl p1 =>
        rw [p1] at hp
        rw [hp]
        refine ⟨0 + (v + e + 0), V2_mul (V2_odd v) hev.1, ?_⟩
        rw [s2_double1]
        have h2 := hev.2
        rw [s2_double] at h2
        exact Nat.le_antisymm (by lin [v, e, s2 v] using h2) (by lin [v, e, s2 v] using h2.symm)
      | inr p0 =>
        have p0' : par (m + 1) = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ p0) (Nat.zero_le _)
        rw [p0', Nat.add_zero] at hp
        rw [hp]
        exact ⟨v + e + 0, hev.1, hev.2⟩

theorem kummer (n : Nat) : V2 (choose (2 * n) n) (s2 n) := by
  have ⟨e, he, hs⟩ := legendre n n (Nat.le_refl n)
  have ⟨e2, he2, hs2⟩ := legendre (2 * n) (2 * n) (Nat.le_refl _)
  rw [s2_double] at hs2
  have hcm := choose_mul_fact n n
  have e1 : n + n = 2 * n := (Nat.two_mul n).symm
  rw [e1] at hcm
  rw [← hcm] at he2
  have e3 : e2 = (e + e) + s2 n := by
    have h4 : e2 + s2 n = ((e + e) + s2 n) + s2 n := by
      rw [hs2]
      have h5 : 2 * n = 2 * (e + s2 n) := by rw [hs]
      rw [h5]
      nring [e, s2 n]
    exact add_right_cancel h4
  rw [e3, Nat.mul_comm] at he2
  exact V2_cancel he2 (V2_mul he he)

theorem kummer_pow2 (k : Nat) : V2 (choose (2 * 2 ^ k) (2 ^ k)) 1 := by
  have h := kummer (2 ^ k)
  rw [s2_pow2] at h
  exact h

end BalancedGrid
