import BalancedGrid.Pow2

/-!
# BalancedGrid.Sparse: Gap congruence lemma (`lemmaG`) and sparse binary-exponent theorem (`thmS`) for general `h`-term exponents (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

theorem lemmaG_D (c d M0 n : Nat) (hM : M0 + 1 < 2 ^ (c + 1)) :
    ∃ C, D (2 ^ (c + 1 + d) + (M0 + 1)) n = B (2 ^ d) n * D (M0 + 1) n + 2 ^ (d + 2) * C := by
  have hR := nodup_cols n
  have hL : 2 * (2 ^ (c + 1 + d) + (M0 + 1)) = 2 ^ ((d + 1) + (c + 1)) + 2 * (M0 + 1) := by
    have e1 : (d + 1) + (c + 1) = (c + 1 + d) + 1 := by nring [c, d]
    rw [e1]
    show 2 * (2 ^ (c + 1 + d) + (M0 + 1)) = 2 ^ (c + 1 + d) * 2 + 2 * (M0 + 1)
    nring [2 ^ (c + 1 + d), M0]
  have hPQ : 2 ^ (c + 1 + d) = 2 ^ (c + 1) * 2 ^ d := pow2_add (c + 1) d
  unfold D
  rw [hL, lsum_words_add]

  have hx : ∀ x, x ∈ words (cols n) (2 * (M0 + 1)) → ∃ cx,
      lsum (words (cols n) (2 ^ ((d + 1) + (c + 1))))
        (fun y => ind (hdIs (r0 n) (x ++ y) && decide (kap (2 * n) (x ++ y) = rep (2 * n) (2 ^ (c + 1 + d) + (M0 + 1)))))
      = (ind (hdIs (r0 n) x) * ind (decide (kap (2 * n) x = rep (2 * n) (M0 + 1)))) * B (2 ^ d) n
        + 2 ^ (d + 2) * cx := by
    intro x hxw
    have hxl := length_of_words hxw
    have hxc := colsLen_of_words hxw

    have hhd : ∀ y, hdIs (r0 n) (x ++ y) = hdIs (r0 n) x := by
      intro y
      cases x with
      | nil => exact Nat.noConfusion hxl
      | cons c0 x' => rfl
    let G : List Nat → Nat := fun v => ind (decide (vadd (kap (2 * n) x) v = rep (2 * n) (2 ^ (c + 1 + d) + (M0 + 1))))
    let F : Nat → List (List Bool) → Nat := fun i w => G (smul (2 ^ i) (kap (2 * n) w))
    have e2 : lsum (words (cols n) (2 ^ ((d + 1) + (c + 1))))
        (fun y => ind (hdIs (r0 n) (x ++ y) && decide (kap (2 * n) (x ++ y) = rep (2 * n) (2 ^ (c + 1 + d) + (M0 + 1)))))
        = ind (hdIs (r0 n) x) * lsum (words (cols n) (2 ^ ((d + 1) + (c + 1)))) (F 0) := by
      rw [← lsum_mul]
      refine lsum_congr _ (fun y hy => ?_)
      rw [ind_and, hhd y, kap_append (2 * n) x y (colsLen_of_words hy)]
      show _ = ind (hdIs (r0 n) x) * G (smul 1 (kap (2 * n) y))
      rw [smul_one]
    have ⟨C1, hC1⟩ := rot_iter (cols n) hR (d + 1) (c + 1) F
      (fun i w hw => by
        show G (smul (2 ^ i) (kap (2 * n) (rot1 w))) = G (smul (2 ^ i) (kap (2 * n) w))
        rw [kap_rot1 (2 * n) w (fun c hc => (mem_cols.1 (hw c hc)).1)])
      (fun i z hz => by
        show G (smul (2 ^ i) (kap (2 * n) (z ++ z))) = G (smul (2 ^ i * 2) (kap (2 * n) z))
        rw [kap_sq (2 * n) (2 ^ i) z (fun c hc => (mem_cols.1 (hz c hc)).1)])
    have e3 : lsum (words (cols n) (2 ^ (d + 1))) (F (c + 1))
        = ind (decide (kap (2 * n) x = rep (2 * n) (M0 + 1))) * B (2 ^ d) n := by
      rw [B_eq_lsum, ← lsum_mul]
      have e4 : 2 ^ (d + 1) = 2 * 2 ^ d := Nat.mul_comm _ _
      rw [e4]
      refine lsum_congr _ (fun v hv => ?_)
      show ind (decide (vadd (kap (2 * n) x) (smul (2 ^ (c + 1)) (kap (2 * n) v))
        = rep (2 * n) (2 ^ (c + 1 + d) + (M0 + 1)))) = _
      rw [hPQ]
      exact force_ind (2 ^ (c + 1)) (2 ^ d) (M0 + 1) hM (2 * n) _ _ (length_kap _ x hxc)
        (length_kap _ v (colsLen_of_words hv)) (fun y hy => by
          have h := kap_le (2 * n) x y hy
          rw [hxl] at h; exact h)
    refine ⟨ind (hdIs (r0 n) x) * C1, ?_⟩
    rw [e2, hC1, e3]
    show ind (hdIs (r0 n) x) * (ind (decide (kap (2 * n) x = rep (2 * n) (M0 + 1))) * B (2 ^ d) n
      + 2 ^ (d + 2) * C1) = _
    nring [ind (hdIs (r0 n) x), ind (decide (kap (2 * n) x = rep (2 * n) (M0 + 1))), B (2 ^ d) n,
      2 ^ (d + 2), C1]
  have ⟨C, hC⟩ := lsum_cong (2 ^ (d + 2)) _ hx
  refine ⟨C, ?_⟩
  rw [hC, lsum_mul_right, Nat.mul_comm (B (2 ^ d) n)]
  congr 2
  exact lsum_congr _ (fun x _ => (ind_and _ _).symm)

theorem lemmaG (c d M0 n : Nat) (hM : M0 + 1 < 2 ^ (c + 1)) :
    ∃ C, B (2 ^ (c + 1 + d) + (M0 + 1)) n = B (2 ^ d) n * B (M0 + 1) n + 2 ^ (d + 2) * choose (2 * n) n * C := by
  have ⟨C, hC⟩ := lemmaG_D c d M0 n hM
  refine ⟨C, ?_⟩
  show B ((2 ^ (c + 1 + d) + M0) + 1) n = _
  rw [B_norm, B_norm]
  show choose (2 * n) n * D (2 ^ (c + 1 + d) + (M0 + 1)) n = _
  rw [hC]
  nring [choose (2 * n) n, B (2 ^ d) n, D (M0 + 1) n, 2 ^ (d + 2), C]

theorem gap_step (c d M0 n t : Nat) (hM : M0 + 1 < 2 ^ (c + 1)) (hD : V2 (D (M0 + 1) n) t)
    (ht : t + s2 n < d + 2) : V2 (D (2 ^ (c + 1 + d) + (M0 + 1)) n) (s2 n + t) := by
  have ⟨C, hC⟩ := lemmaG_D c d M0 n hM
  rw [hC]
  exact V2_add_high (V2_mul (thm1 d n) hD) (by rw [Nat.add_comm]; exact ht) C

def msum : List Nat → Nat
  | [] => 0
  | e :: es => 2 ^ e + msum es

def SOK (s : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | e, e' :: es => e' < e ∧ (es.length + 1) * s + e' ≤ e ∧ SOK s e' es

def Sparse (s : Nat) : List Nat → Prop
  | [] => False
  | e :: es => SOK s e es

theorem msum_lt (s : Nat) : ∀ (es : List Nat) (e : Nat), SOK s e es → msum (e :: es) < 2 ^ (e + 1)
  | [], e, _ => by
    show 2 ^ e + 0 < 2 ^ (e + 1)
    rw [pow2_succ]
    have h := pow2_pos e
    lin [2 ^ e] using h
  | e' :: es, e, h => by
    have h1 := msum_lt s es e' h.2.2
    have h2 : 2 ^ (e' + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (Nat.succ_pos 1) h.1
    show 2 ^ e + msum (e' :: es) < 2 ^ (e + 1)
    rw [pow2_succ]
    lin [2 ^ e, msum (e' :: es), 2 ^ (e' + 1)] using h1, h2

theorem pos_pred (e : Nat) : ∃ K, 2 ^ e = K + 1 := by
  have h := pow2_pos e
  cases hc : 2 ^ e with
  | zero => rw [hc] at h; exact absurd h (Nat.not_succ_le_zero 0)
  | succ K => exact ⟨K, rfl⟩

theorem thmS_D (n : Nat) : ∀ (es : List Nat) (e : Nat), SOK (s2 n) e es →
    V2 (D (msum (e :: es)) n) (es.length * s2 n)
  | [], e, _ => by
    show V2 (D (2 ^ e + 0) n) (0 * s2 n)
    rw [Nat.add_zero, Nat.zero_mul]
    exact D_pow2_odd e n
  | e' :: es, e, h => by
    have ⟨h1, h2, h3⟩ := h
    have ih := thmS_D n es e' h3
    have hlt := msum_lt (s2 n) es e' h3
    have ⟨K, hK⟩ := pos_pred e'
    have hM0 : msum (e' :: es) = (K + msum es) + 1 := by
      show 2 ^ e' + msum es = _
      rw [hK, Nat.succ_add]
    rw [hM0] at ih hlt
    have ⟨d, hd⟩ := Nat.le.dest h1
    have ht : es.length * s2 n + s2 n < d + 2 := by
      rw [← hd] at h2
      have e5 : (es.length + 1) * s2 n = es.length * s2 n + s2 n := Nat.succ_mul _ _
      rw [e5] at h2
      lin [es.length * s2 n, s2 n, e', d] using h2
    have hs := gap_step e' d (K + msum es) n (es.length * s2 n) hlt ih ht
    show V2 (D (2 ^ e + msum (e' :: es)) n) ((es.length + 1) * s2 n)
    rw [← hd, hM0, Nat.succ_mul, Nat.add_comm (es.length * s2 n)]
    exact hs

theorem thmS (n : Nat) : ∀ (es : List Nat), Sparse (s2 n) es → V2 (B (msum es) n) (es.length * s2 n)
  | [], h => absurd h (fun h => h)
  | e :: es, h => by
    have hD := thmS_D n es e h
    have ⟨K, hK⟩ := pos_pred e
    have e1 : msum (e :: es) = (K + msum es) + 1 := by
      show 2 ^ e + msum es = _
      rw [hK, Nat.succ_add]
    rw [e1] at hD ⊢
    rw [B_norm]
    have h2 := V2_mul (kummer n) hD
    have e5 : (es.length + 1) * s2 n = s2 n + es.length * s2 n := by
      rw [Nat.succ_mul, Nat.add_comm]
    show V2 _ ((es.length + 1) * s2 n)
    rw [e5]
    exact h2

theorem s2_pow_add : ∀ (e x : Nat), x < 2 ^ e → s2 (2 ^ e + x) = s2 x + 1
  | 0, x, h => by
    have e0 : x = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le x)
    rw [e0]; rfl
  | e + 1, x, h => by
    have hp := half_par x
    have hh : half x < 2 ^ e := by
      cases Nat.lt_or_ge (half x) (2 ^ e) with
      | inl hl => exact hl
      | inr hg =>
        have h2 := Nat.mul_le_mul_left 2 hg
        have h3 : x < 2 ^ e * 2 := h
        exact absurd h3 (by intro h4; lin [x, half x, par x, 2 ^ e] using hp.symm, h2, h4)
    have ih := s2_pow_add e (half x) hh
    generalize half x = y at hp hh ih
    cases Nat.eq_or_lt_of_le (par_le x) with
    | inl p1 =>
      rw [p1] at hp
      rw [hp]
      have e1 : 2 ^ (e + 1) + (2 * y + 1) = 2 * (2 ^ e + y) + 1 := by
        show 2 ^ e * 2 + (2 * y + 1) = _; nring [2 ^ e, y]
      rw [e1, s2_double1, ih, s2_double1]
    | inr p0 =>
      have p0' : par x = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ p0) (Nat.zero_le _)
      rw [p0', Nat.add_zero] at hp
      rw [hp]
      have e1 : 2 ^ (e + 1) + 2 * y = 2 * (2 ^ e + y) := by
        show 2 ^ e * 2 + 2 * y = _; nring [2 ^ e, y]
      rw [e1, s2_double, ih, s2_double]

theorem s2_msum (s : Nat) : ∀ (es : List Nat) (e : Nat), SOK s e es → s2 (msum (e :: es)) = es.length + 1
  | [], e, _ => by show s2 (2 ^ e + 0) = 1; rw [Nat.add_zero, s2_pow2]
  | e' :: es, e, h => by
    have h1 := msum_lt s es e' h.2.2
    have h2 : 2 ^ (e' + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (Nat.succ_pos 1) h.1
    show s2 (2 ^ e + msum (e' :: es)) = (es.length + 1) + 1
    rw [s2_pow_add e _ (Nat.lt_of_lt_of_le h1 h2), s2_msum s es e' h.2.2]

end BalancedGrid
