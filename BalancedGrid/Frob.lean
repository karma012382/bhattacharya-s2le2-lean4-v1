import BalancedGrid.Poly

/-!
# BalancedGrid.Frob: Iterated Frobenius folding `P^(2^(i+1)) = P^(2^i)<2> + 2^(i+1) * K_i` and coordinate permutation symmetry (axiom-free).
-/

namespace BalancedGrid.SmallGap
open BalancedGrid.Base BalancedGrid

def off : List V → List V
  | [] => []
  | p :: P => P.map (pad p) ++ off P

theorem ls_off (f : V → Nat) : ∀ P : List V,
    lsum P (fun x => lsum P (fun y => f (pad x y))) = lsum P (fun x => f (pdl 2 x)) + 2 * lsum (off P) f
  | [] => rfl
  | p :: P => by
    show (f (pad p p) + lsum P (fun y => f (pad p y))) + lsum P (fun x => f (pad x p) + lsum P (fun y => f (pad x y)))
      = (f (pdl 2 p) + lsum P (fun x => f (pdl 2 x))) + 2 * lsum (P.map (pad p) ++ off P) f
    rw [lsum_add, ls_off f P, lsum_append, lsum_map, pad_self,
      lsum_congr P (f := fun x => f (pad x p)) (g := fun x => f (pad p x)) (fun x _ => by rw [pad_comm])]
    nring [f (pdl 2 p), lsum P (fun y => f (pad p y)), lsum P (fun x => f (pdl 2 x)), lsum (off P) f]

theorem ls_mul_split {S D K S' D' K' : List V} {c : Nat}
    (h : ∀ f, lsum S f = lsum D f + c * lsum K f) (h' : ∀ f, lsum S' f = lsum D' f + c * lsum K' f)
    (f : V → Nat) :
    lsum (mulP S S') f = lsum (mulP D D') f + c * (lsum (mulP D K') f + lsum (mulP K D') f)
      + c * c * lsum (mulP K K') f := by
  have e : ∀ X : List V, lsum X (fun x => lsum S' (fun y => f (pad x y)))
      = lsum X (fun x => lsum D' (fun y => f (pad x y))) + c * lsum X (fun x => lsum K' (fun y => f (pad x y))) := by
    intro X
    rw [← lsum_mul, ← lsum_add]
    exact lsum_congr X (fun x _ => h' _)
  rw [ls_mul S S', h, e D, e K, ls_mul D D', ls_mul D K', ls_mul K D', ls_mul K K']
  nring [c, lsum D (fun x => lsum D' (fun y => f (pad x y))), lsum D (fun x => lsum K' (fun y => f (pad x y))),
    lsum K (fun x => lsum D' (fun y => f (pad x y))), lsum K (fun x => lsum K' (fun y => f (pad x y)))]

def Kf (P : List V) : Nat → List V
  | 0 => off P
  | i + 1 => mulP (dilP 2 (sq P i)) (Kf P i) ++ sclP (2 ^ i) (mulP (Kf P i) (Kf P i))

theorem sq_step (P : List V) : ∀ (i : Nat) (f : V → Nat),
    lsum (sq P (i + 1)) f = lsum (dilP 2 (sq P i)) f + 2 ^ (i + 1) * lsum (Kf P i) f
  | 0, f => by
    show lsum (mulP P P) f = lsum (dilP 2 P) f + 2 * lsum (off P) f
    rw [ls_mul, ls_dil]; exact ls_off f P
  | i + 1, f => by
    have h := ls_mul_split (sq_step P i) (sq_step P i) f
    show lsum (mulP (sq P (i + 1)) (sq P (i + 1))) f = lsum (dilP 2 (mulP (sq P i) (sq P i))) f
      + 2 ^ (i + 1 + 1) * lsum (mulP (dilP 2 (sq P i)) (Kf P i) ++ sclP (2 ^ i) (mulP (Kf P i) (Kf P i))) f
    rw [h, dil_mul 2 (sq P i) (sq P i) f, mul_comm' (Kf P i) (dilP 2 (sq P i)) f, lsum_append, ls_scl]
    have e1 : 2 ^ (i + 1) = 2 ^ i * 2 := rfl
    have e2 : 2 ^ (i + 1 + 1) = 2 ^ i * 2 * 2 := rfl
    rw [e2, e1]
    nring [2 ^ i, lsum (mulP (dilP 2 (sq P i)) (dilP 2 (sq P i))) f, lsum (mulP (dilP 2 (sq P i)) (Kf P i)) f,
      lsum (mulP (Kf P i) (Kf P i)) f]

theorem tele (S R : Nat → List V)
    (hS : ∀ i f, lsum (S (i + 1)) f = lsum (dilP 2 (S i)) f + lsum (R i) f) (D : Nat) :
    ∀ (k : Nat) (f : V → Nat), (∀ i t, i + 1 + t = k → Dv D (lsum (dilP (2 ^ t) (R i)) f)) →
      ∃ C, lsum (S k) f = lsum (dilP (2 ^ k) (S 0)) f + D * C
  | 0, f, _ => ⟨0, by rw [Nat.mul_zero, Nat.add_zero]; exact (dil_one (S 0) f).symm⟩
  | k + 1, f, h => by
    have ⟨C, hC⟩ := tele S R hS D k (fun x => f (pdl 2 x)) (fun i t e => by
      have ⟨c, hc⟩ := h i (t + 1) (by rw [← e]; rfl)
      refine ⟨c, ?_⟩
      rw [← hc, ls_dil, ls_dil]
      refine lsum_congr _ (fun x _ => ?_)
      rw [pdl_pdl, Nat.mul_comm 2 (2 ^ t)]; rfl)
    have ⟨c, hc⟩ := h k 0 rfl
    have hc' : lsum (R k) f = D * c := by rw [← hc]; exact (dil_one (R k) f).symm
    refine ⟨C + c, ?_⟩
    rw [hS k f, hc', ls_dil, hC, ls_dil, ls_dil,
      lsum_congr (S 0) (f := fun p => f (pdl 2 (pdl (2 ^ k) p))) (g := fun p => f (pdl (2 ^ (k + 1)) p))
        (fun p _ => by rw [pdl_pdl, Nat.mul_comm 2 (2 ^ k)]; rfl)]
    nring [lsum (S 0) (fun p => f (pdl (2 ^ (k + 1)) p)), D, C, c]

def arrV (r : List Bool) (x : V) : V := (arr r x.1, arr r x.2)

def Sy (N : Nat) (P : List V) : Prop :=
  Ln N P ∧ ∀ r : List Bool, r.length = N → ∀ f : V → Nat, lsum P (fun x => f (arrV r x)) = lsum P f

theorem arr_smul (r : List Bool) (s : Nat) (v : List Nat) : arr r (smul s v) = smul s (arr r v) := by
  show sel r (v.map (fun a => s * a)) ++ rej r (v.map (fun a => s * a)) = (sel r v ++ rej r v).map (fun a => s * a)
  rw [sel_map, rej_map, map_append']

theorem arrV_pdl (r : List Bool) (s : Nat) (x : V) : arrV r (pdl s x) = pdl s (arrV r x) := by
  show (arr r (smul s x.1), arr r (smul s x.2)) = (smul s (arr r x.1), smul s (arr r x.2))
  rw [arr_smul r s x.1, arr_smul r s x.2]

theorem arrV_pad {N : Nat} (r : List Bool) (hr : r.length = N) {x y : V}
    (hx : x.1.length = N ∧ x.2.length = N) (hy : y.1.length = N ∧ y.2.length = N) :
    arrV r (pad x y) = pad (arrV r x) (arrV r y) := by
  show (arr r (vadd x.1 y.1), arr r (vadd x.2 y.2)) = (vadd (arr r x.1) (arr r y.1), vadd (arr r x.2) (arr r y.2))
  rw [arr_vadd r x.1 y.1 (by rw [hx.1, hr]) (by rw [hy.1, hr]),
    arr_vadd r x.2 y.2 (by rw [hx.2, hr]) (by rw [hy.2, hr])]

theorem bal_arr {N : Nat} (r : List Bool) (hr : r.length = N) {x : V}
    (hx : x.1.length = N ∧ x.2.length = N) : bal (arrV r x) = bal x := by
  show ind (decide (arr r x.1 = arr r x.2)) = ind (decide (x.1 = x.2))
  exact Decidable.byCases (p := x.1 = x.2)
    (fun e => by rw [ind_dec_true e, ind_dec_true (by rw [e])])
    (fun ne => by rw [ind_dec_false ne, ind_dec_false (fun e => ne
      (arr_inj r x.1 x.2 (by rw [hx.1, hr]) (by rw [hx.2, hr]) e))])

theorem sy_mul {N : Nat} {P Q : List V} (hP : Sy N P) (hQ : Sy N Q) : Sy N (mulP P Q) := by
  refine ⟨ln_mul hP.1 hQ.1, fun r hr f => ?_⟩
  rw [ls_mul, ls_mul]
  rw [lsum_congr P (g := fun p => lsum Q (fun q => f (pad (arrV r p) q))) (fun p hp => by
    rw [← hQ.2 r hr (fun q => f (pad (arrV r p) q))]
    exact lsum_congr Q (fun q hq => by rw [arrV_pad r hr (hP.1 p hp) (hQ.1 q hq)]))]
  exact hP.2 r hr (fun p => lsum Q (fun q => f (pad p q)))

theorem sy_dil {N : Nat} {P : List V} (s : Nat) (hP : Sy N P) : Sy N (dilP s P) := by
  refine ⟨ln_dil s hP.1, fun r hr f => ?_⟩
  rw [ls_dil, ls_dil, lsum_congr P (g := fun p => f (pdl s (arrV r p))) (fun p _ => by rw [arrV_pdl])]
  exact hP.2 r hr (fun p => f (pdl s p))

theorem sy_bar {N : Nat} {P : List V} (hP : Sy N P) : Sy N (barP P) := by
  refine ⟨ln_bar hP.1, fun r hr f => ?_⟩
  rw [ls_bar, ls_bar]
  exact hP.2 r hr (fun p => f (psw p))

theorem sy_append {N : Nat} {P Q : List V} (hP : Sy N P) (hQ : Sy N Q) : Sy N (P ++ Q) := by
  refine ⟨ln_append hP.1 hQ.1, fun r hr f => ?_⟩
  rw [lsum_append, lsum_append, hP.2 r hr f, hQ.2 r hr f]

theorem sy_scl {N : Nat} {P : List V} (c : Nat) (hP : Sy N P) : Sy N (sclP c P) := by
  refine ⟨ln_scl hP.1 c, fun r hr f => ?_⟩
  rw [ls_scl, ls_scl, hP.2 r hr f]

theorem sy_one (N : Nat) : Sy N [zv N] := by
  refine ⟨ln_one N, fun r hr f => ?_⟩
  show f (arr r (rep N 0), arr r (rep N 0)) + 0 = f (rep N 0, rep N 0) + 0
  have e := arr_rep 0 r
  rw [hr] at e
  rw [e]

theorem ln_off {N : Nat} : ∀ {P : List V}, Ln N P → Ln N (off P)
  | [], _ => ln_nil N
  | p :: P, h => by
    have hp := h p (List.Mem.head _)
    have hP : Ln N P := fun x hx => h x (List.Mem.tail _ hx)
    refine ln_append (fun x hx => ?_) (ln_off hP)
    have ⟨q, hq, e⟩ := mem_map_iff.1 hx
    have h2 := hP q hq
    rw [← e]
    exact ⟨by show (vadd p.1 q.1).length = N; rw [length_vadd _ _ (by rw [hp.1, h2.1]), hp.1],
      by show (vadd p.2 q.2).length = N; rw [length_vadd _ _ (by rw [hp.2, h2.2]), hp.2]⟩

theorem sy_off {N : Nat} {P : List V} (hP : Sy N P) : Sy N (off P) := by
  refine ⟨ln_off hP.1, fun r hr f => ?_⟩
  have h1 := sq_step P 0 (fun x => f (arrV r x))
  have h2 := sq_step P 0 f
  have h3 : lsum (sq P 1) (fun x => f (arrV r x)) = lsum (sq P 1) f := (sy_mul hP hP).2 r hr f
  have h4 : lsum (dilP 2 (sq P 0)) (fun x => f (arrV r x)) = lsum (dilP 2 (sq P 0)) f := (sy_dil 2 hP).2 r hr f
  rw [h3, h4, h2] at h1
  exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) (BalancedGrid.Base.add_left_cancel h1)).symm

theorem sy_sq {N : Nat} {P : List V} (hP : Sy N P) : ∀ k, Sy N (sq P k)
  | 0 => hP
  | k + 1 => sy_mul (sy_sq hP k) (sy_sq hP k)

theorem sy_pw {N : Nat} {P : List V} (hP : Sy N P) : ∀ n, Sy N (pw N P n)
  | 0 => sy_one N
  | n + 1 => sy_mul hP (sy_pw hP n)

theorem sy_Kf {N : Nat} {P : List V} (hP : Sy N P) : ∀ i, Sy N (Kf P i)
  | 0 => sy_off hP
  | i + 1 => sy_append (sy_mul (sy_dil 2 (sy_sq hP i)) (sy_Kf hP i))
      (sy_scl (2 ^ i) (sy_mul (sy_Kf hP i) (sy_Kf hP i)))

end BalancedGrid.SmallGap
