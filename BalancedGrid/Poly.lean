import BalancedGrid.Defs
import BalancedGrid.Val

/-!
# BalancedGrid.Poly: Axiom-free Laurent polynomials represented as pairs of natural-number exponent vectors, with constant term `ct`.
-/

namespace BalancedGrid.SmallGap
open BalancedGrid.Base BalancedGrid

abbrev V := List Nat × List Nat

def pad (x y : V) : V := (vadd x.1 y.1, vadd x.2 y.2)
def pdl (s : Nat) (x : V) : V := (smul s x.1, smul s x.2)
def psw (x : V) : V := (x.2, x.1)

def bal (x : V) : Nat := ind (decide (x.1 = x.2))

theorem pad_comm (x y : V) : pad x y = pad y x := by
  show (vadd x.1 y.1, vadd x.2 y.2) = (vadd y.1 x.1, vadd y.2 x.2)
  rw [vadd_comm x.1 y.1, vadd_comm x.2 y.2]

theorem pad_assoc (x y z : V) : pad (pad x y) z = pad x (pad y z) := by
  show (vadd (vadd x.1 y.1) z.1, vadd (vadd x.2 y.2) z.2) = (vadd x.1 (vadd y.1 z.1), vadd x.2 (vadd y.2 z.2))
  rw [vadd_assoc x.1 y.1 z.1, vadd_assoc x.2 y.2 z.2]

theorem pad_left_comm (x y z : V) : pad x (pad y z) = pad y (pad x z) := by
  rw [← pad_assoc, pad_comm x y, pad_assoc]

theorem pad4 (a b c d : V) : pad (pad a b) (pad c d) = pad (pad a c) (pad b d) := by
  rw [pad_assoc, pad_left_comm b c d, ← pad_assoc]

theorem pdl_pad (s : Nat) (x y : V) : pdl s (pad x y) = pad (pdl s x) (pdl s y) := by
  show (smul s (vadd x.1 y.1), smul s (vadd x.2 y.2))
    = (vadd (smul s x.1) (smul s y.1), vadd (smul s x.2) (smul s y.2))
  rw [smul_vadd s x.1 y.1, smul_vadd s x.2 y.2]

theorem smul_smul (s t : Nat) : ∀ v : List Nat, smul s (smul t v) = smul (s * t) v
  | [] => rfl
  | a :: v => by
    show (s * (t * a)) :: smul s (smul t v) = (s * t * a) :: smul (s * t) v
    rw [smul_smul s t v, BalancedGrid.Base.mul_assoc]

theorem pdl_pdl (s t : Nat) (x : V) : pdl s (pdl t x) = pdl (s * t) x := by
  show (smul s (smul t x.1), smul s (smul t x.2)) = (smul (s * t) x.1, smul (s * t) x.2)
  rw [smul_smul s t x.1, smul_smul s t x.2]

theorem pdl_one (x : V) : pdl 1 x = x := by
  show (smul 1 x.1, smul 1 x.2) = (x.1, x.2)
  rw [smul_one x.1, smul_one x.2]

theorem vadd_self : ∀ v : List Nat, vadd v v = smul 2 v
  | [] => rfl
  | a :: v => by show (a + a) :: vadd v v = (2 * a) :: smul 2 v; rw [vadd_self v, Nat.two_mul]

theorem pad_self (x : V) : pad x x = pdl 2 x := by
  show (vadd x.1 x.1, vadd x.2 x.2) = (smul 2 x.1, smul 2 x.2)
  rw [vadd_self x.1, vadd_self x.2]

theorem psw_psw (x : V) : psw (psw x) = x := rfl
theorem psw_pad (x y : V) : psw (pad x y) = pad (psw x) (psw y) := rfl
theorem psw_pdl (s : Nat) (x : V) : psw (pdl s x) = pdl s (psw x) := rfl

theorem bal_psw (x : V) : bal (psw x) = bal x := by
  show ind (decide (x.2 = x.1)) = ind (decide (x.1 = x.2))
  exact Decidable.byCases (p := x.1 = x.2)
    (fun e => by rw [ind_dec_true e, ind_dec_true e.symm])
    (fun ne => by rw [ind_dec_false ne, ind_dec_false (fun e => ne e.symm)])

def mulP (P Q : List V) : List V := bindL P (fun p => Q.map (pad p))
def dilP (s : Nat) (P : List V) : List V := P.map (pdl s)
def barP (P : List V) : List V := P.map psw
def sclP : Nat → List V → List V
  | 0, _ => []
  | c + 1, P => P ++ sclP c P
def ct (P : List V) : Nat := lsum P bal

def EQ (P Q : List V) : Prop := ∀ f : V → Nat, lsum P f = lsum Q f

theorem EQ.rfl' (P : List V) : EQ P P := fun _ => rfl
theorem EQ.symm' {P Q : List V} (h : EQ P Q) : EQ Q P := fun f => (h f).symm
theorem EQ.trans' {P Q R : List V} (h : EQ P Q) (k : EQ Q R) : EQ P R := fun f => (h f).trans (k f)

theorem ls_mul (P Q : List V) (f : V → Nat) :
    lsum (mulP P Q) f = lsum P (fun p => lsum Q (fun q => f (pad p q))) := by
  show lsum (bindL P _) f = _
  rw [lsum_bindL]
  exact lsum_congr P (fun p _ => lsum_map (pad p) f Q)

theorem ls_dil (s : Nat) (P : List V) (f : V → Nat) : lsum (dilP s P) f = lsum P (fun p => f (pdl s p)) :=
  lsum_map (pdl s) f P

theorem ls_bar (P : List V) (f : V → Nat) : lsum (barP P) f = lsum P (fun p => f (psw p)) :=
  lsum_map psw f P

theorem ls_scl (f : V → Nat) : ∀ (c : Nat) (P : List V), lsum (sclP c P) f = c * lsum P f
  | 0, P => (Nat.zero_mul _).symm
  | c + 1, P => by
    show lsum (P ++ sclP c P) f = _
    rw [lsum_append, ls_scl f c P, Nat.succ_mul, Nat.add_comm]

theorem mul_congr {P P' Q Q' : List V} (h : EQ P P') (k : EQ Q Q') : EQ (mulP P Q) (mulP P' Q') := fun f => by
  rw [ls_mul, ls_mul, lsum_congr P (fun p _ => k (fun q => f (pad p q)))]
  exact h _

theorem dil_congr {P P' : List V} (s : Nat) (h : EQ P P') : EQ (dilP s P) (dilP s P') := fun f => by
  rw [ls_dil, ls_dil]; exact h _

theorem bar_congr {P P' : List V} (h : EQ P P') : EQ (barP P) (barP P') := fun f => by
  rw [ls_bar, ls_bar]; exact h _

theorem mul_comm' (P Q : List V) : EQ (mulP P Q) (mulP Q P) := fun f => by
  rw [ls_mul, ls_mul, lsum_swap]
  exact lsum_congr Q (fun q _ => lsum_congr P (fun p _ => by rw [pad_comm]))

theorem mul_assoc' (P Q R : List V) : EQ (mulP (mulP P Q) R) (mulP P (mulP Q R)) := fun f => by
  rw [ls_mul, ls_mul, ls_mul]
  refine lsum_congr P (fun p _ => ?_)
  rw [ls_mul]
  exact lsum_congr Q (fun q _ => lsum_congr R (fun r _ => by rw [pad_assoc]))

theorem mul4 (P Q R S : List V) : EQ (mulP (mulP P Q) (mulP R S)) (mulP (mulP P R) (mulP Q S)) := by
  have h1 := mul_assoc' P Q (mulP R S)
  have h2 : EQ (mulP Q (mulP R S)) (mulP R (mulP Q S)) :=
    ((mul_assoc' Q R S).symm'.trans' (mul_congr (mul_comm' Q R) (EQ.rfl' S))).trans' (mul_assoc' R Q S)
  exact (h1.trans' (mul_congr (EQ.rfl' P) h2)).trans' (mul_assoc' P R (mulP Q S)).symm'

theorem dil_mul (s : Nat) (P Q : List V) : EQ (dilP s (mulP P Q)) (mulP (dilP s P) (dilP s Q)) := fun f => by
  rw [ls_dil, ls_mul, ls_mul, ls_dil]
  refine lsum_congr P (fun p _ => ?_)
  rw [ls_dil]
  exact lsum_congr Q (fun q _ => by rw [pdl_pad])

theorem dil_dil (s t : Nat) (P : List V) : EQ (dilP s (dilP t P)) (dilP (s * t) P) := fun f => by
  rw [ls_dil, ls_dil, ls_dil]
  exact lsum_congr P (fun p _ => by rw [pdl_pdl])

theorem dil_one (P : List V) : EQ (dilP 1 P) P := fun f => by
  rw [ls_dil]; exact lsum_congr P (fun p _ => by rw [pdl_one])

theorem bar_mul (P Q : List V) : EQ (barP (mulP P Q)) (mulP (barP P) (barP Q)) := fun f => by
  rw [ls_bar, ls_mul, ls_mul, ls_bar]
  refine lsum_congr P (fun p _ => ?_)
  rw [ls_bar]; rfl

theorem bar_dil (s : Nat) (P : List V) : EQ (barP (dilP s P)) (dilP s (barP P)) := fun f => by
  rw [ls_bar, ls_dil, ls_dil, ls_bar]; rfl

theorem bar_bar (P : List V) : EQ (barP (barP P)) P := fun f => by
  rw [ls_bar, ls_bar]; rfl

theorem ct_congr {P Q : List V} (h : EQ P Q) : ct P = ct Q := h bal

theorem ct_bar (P : List V) : ct (barP P) = ct P := by
  show lsum (barP P) bal = lsum P bal
  rw [ls_bar]; exact lsum_congr P (fun p _ => bal_psw p)

theorem mul_append_left (P P' Q : List V) (f : V → Nat) :
    lsum (mulP (P ++ P') Q) f = lsum (mulP P Q) f + lsum (mulP P' Q) f := by
  rw [ls_mul, ls_mul, ls_mul, lsum_append]

def Ln (N : Nat) (P : List V) : Prop := ∀ x, x ∈ P → x.1.length = N ∧ x.2.length = N

def zv (N : Nat) : V := (rep N 0, rep N 0)

theorem pad_zv {N : Nat} {x : V} (h : x.1.length = N ∧ x.2.length = N) : pad (zv N) x = x := by
  show (vadd (rep N 0) x.1, vadd (rep N 0) x.2) = (x.1, x.2)
  have h1 := vadd_zero x.1
  have h2 := vadd_zero x.2
  rw [h.1] at h1; rw [h.2] at h2
  rw [h1, h2]

theorem one_mul' {N : Nat} {P : List V} (h : Ln N P) : EQ (mulP [zv N] P) P := fun f => by
  rw [ls_mul]
  show lsum P (fun q => f (pad (zv N) q)) + 0 = _
  rw [Nat.add_zero]
  exact lsum_congr P (fun x hx => by rw [pad_zv (h x hx)])

theorem mul_one' {N : Nat} {P : List V} (h : Ln N P) : EQ (mulP P [zv N]) P :=
  (mul_comm' P [zv N]).trans' (one_mul' h)

theorem ln_mul {N : Nat} {P Q : List V} (hP : Ln N P) (hQ : Ln N Q) : Ln N (mulP P Q) := fun x hx => by
  have ⟨p, hp, h⟩ := mem_bindL.1 hx
  have ⟨q, hq, e⟩ := mem_map_iff.1 h
  have h1 := hP p hp
  have h2 := hQ q hq
  rw [← e]
  exact ⟨by show (vadd p.1 q.1).length = N; rw [length_vadd _ _ (by rw [h1.1, h2.1]), h1.1],
    by show (vadd p.2 q.2).length = N; rw [length_vadd _ _ (by rw [h1.2, h2.2]), h1.2]⟩

theorem ln_dil {N : Nat} {P : List V} (s : Nat) (h : Ln N P) : Ln N (dilP s P) := fun x hx => by
  have ⟨p, hp, e⟩ := mem_map_iff.1 hx
  have h1 := h p hp
  rw [← e]
  exact ⟨by show (smul s p.1).length = N; rw [length_smul, h1.1], by show (smul s p.2).length = N; rw [length_smul, h1.2]⟩

theorem ln_bar {N : Nat} {P : List V} (h : Ln N P) : Ln N (barP P) := fun x hx => by
  have ⟨p, hp, e⟩ := mem_map_iff.1 hx
  rw [← e]; exact ⟨(h p hp).2, (h p hp).1⟩

theorem ln_append {N : Nat} {P Q : List V} (hP : Ln N P) (hQ : Ln N Q) : Ln N (P ++ Q) := fun x hx => by
  cases mem_append_iff.1 hx with
  | inl h => exact hP x h
  | inr h => exact hQ x h

theorem ln_nil (N : Nat) : Ln N [] := fun _ h => absurd h (fun h => not_mem_nil h)

theorem ln_scl {N : Nat} {P : List V} (h : Ln N P) : ∀ c, Ln N (sclP c P)
  | 0 => ln_nil N
  | c + 1 => ln_append h (ln_scl h c)

theorem ln_one (N : Nat) : Ln N [zv N] := fun x hx => by
  cases hx with
  | head => exact ⟨length_rep 0 N, length_rep 0 N⟩
  | tail _ h => exact absurd h (fun h => not_mem_nil h)

def pw (N : Nat) (P : List V) : Nat → List V
  | 0 => [zv N]
  | n + 1 => mulP P (pw N P n)

def sq (P : List V) : Nat → List V
  | 0 => P
  | k + 1 => mulP (sq P k) (sq P k)

theorem ln_pw {N : Nat} {P : List V} (h : Ln N P) : ∀ n, Ln N (pw N P n)
  | 0 => ln_one N
  | n + 1 => ln_mul h (ln_pw h n)

theorem ln_sq {N : Nat} {P : List V} (h : Ln N P) : ∀ k, Ln N (sq P k)
  | 0 => h
  | k + 1 => ln_mul (ln_sq h k) (ln_sq h k)

theorem pw_add {N : Nat} {P : List V} (h : Ln N P) (b : Nat) :
    ∀ a, EQ (pw N P (a + b)) (mulP (pw N P a) (pw N P b))
  | 0 => by rw [Nat.zero_add]; exact (one_mul' (ln_pw h b)).symm'
  | a + 1 => by
    rw [Nat.add_right_comm]
    exact (mul_congr (EQ.rfl' P) (pw_add h b a)).trans' (mul_assoc' P (pw N P a) (pw N P b)).symm'

theorem pw_sq {N : Nat} {P : List V} (h : Ln N P) (q : Nat) :
    ∀ k, EQ (pw N P (2 ^ k * q)) (sq (pw N P q) k)
  | 0 => by
    have e : 2 ^ 0 * q = q := Nat.one_mul q
    rw [e]; exact EQ.rfl' _
  | k + 1 => by
    have e : 2 ^ (k + 1) * q = 2 ^ k * q + 2 ^ k * q := by
      show 2 ^ k * 2 * q = _
      nring [2 ^ k, q]
    rw [e]
    exact (pw_add h (2 ^ k * q) (2 ^ k * q)).trans' (mul_congr (pw_sq h q k) (pw_sq h q k))

theorem sq_congr {P Q : List V} (h : EQ P Q) : ∀ k, EQ (sq P k) (sq Q k)
  | 0 => h
  | k + 1 => mul_congr (sq_congr h k) (sq_congr h k)

theorem sq_mul (P Q : List V) : ∀ k, EQ (sq (mulP P Q) k) (mulP (sq P k) (sq Q k))
  | 0 => EQ.rfl' _
  | k + 1 => (mul_congr (sq_mul P Q k) (sq_mul P Q k)).trans' (mul4 _ _ _ _)

theorem sq_bar (P : List V) : ∀ k, EQ (sq (barP P) k) (barP (sq P k))
  | 0 => EQ.rfl' _
  | k + 1 => (mul_congr (sq_bar P k) (sq_bar P k)).trans' (bar_mul _ _).symm'

end BalancedGrid.SmallGap
