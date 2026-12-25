import BalancedGrid.Frob

/-!
# BalancedGrid.Core: Gap-free binary-digit induction establishing exact 2-adic valuations of constant terms `ct (A^m)` (axiom-free).
-/

namespace BalancedGrid.SmallGap
open BalancedGrid.Base BalancedGrid

theorem pow_pos2 (k : Nat) : 0 < 2 ^ k := pow2_pos k

theorem s2_split : ∀ (t q r : Nat), r < 2 ^ t → s2 (2 ^ t * q + r) = s2 q + s2 r
  | 0, q, r, h => by
    have e : r = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le r)
    have e1 : 2 ^ 0 * q = q := Nat.one_mul q
    rw [e, e1]; rfl
  | t + 1, q, r, h => by
    have hp := half_par r
    generalize half r = v at hp
    have hlt : v < 2 ^ t := by
      cases Nat.lt_or_ge v (2 ^ t) with
      | inl h1 => exact h1
      | inr h1 =>
        have h2 : r < 2 ^ t * 2 := h
        have h3 := Nat.mul_le_mul_left 2 h1
        exact absurd (lin_help h2 h3 hp) (fun h => h)
    have ih := s2_split t q v hlt
    cases Nat.eq_or_lt_of_le (par_le r) with
    | inl p1 =>
      rw [p1] at hp
      have e : 2 ^ (t + 1) * q + r = 2 * (2 ^ t * q + v) + 1 := by
        rw [hp]; show 2 ^ t * 2 * q + (2 * v + 1) = _
        nring [2 ^ t, q, v]
      rw [e, s2_double1, ih, hp, s2_double1, Nat.add_assoc]
    | inr p0 =>
      have p0' : par r = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ p0) (Nat.zero_le _)
      rw [p0'] at hp
      have e : 2 ^ (t + 1) * q + r = 2 * (2 ^ t * q + v) := by
        rw [hp]; show 2 ^ t * 2 * q + (2 * v + 0) = _
        nring [2 ^ t, q, v]
      rw [e, s2_double, ih, hp]
      show _ = s2 q + s2 (2 * v)
      rw [s2_double]
where
  lin_help {r v t p : Nat} (h2 : r < 2 ^ t * 2) (h3 : 2 * 2 ^ t ≤ 2 * v) (hp : r = 2 * v + p) : False := by
    lin [r, 2 ^ t, v, p] using h2, h3, hp.symm

theorem s2_le_of_lt : ∀ (i q : Nat), q < 2 ^ i → s2 q ≤ i
  | 0, q, h => by
    have e : q = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ h) (Nat.zero_le q)
    rw [e]; exact Nat.le_refl 0
  | i + 1, q, h => by
    have hp := half_par q
    have hlt : half q < 2 ^ i := by
      cases Nat.lt_or_ge (half q) (2 ^ i) with
      | inl h1 => exact h1
      | inr h1 =>
        have h2 : q < 2 ^ i * 2 := h
        have h3 := Nat.mul_le_mul_left 2 h1
        exact absurd (s2_split.lin_help h2 h3 hp) (fun h => h)
    have ih := s2_le_of_lt i (half q) hlt
    rw [s2_rec q, Nat.add_comm]
    exact Nat.add_le_add ih (par_le q)

theorem div_ex {P : Nat} (hP : 0 < P) : ∀ r : Nat, ∃ q s, r = P * q + s ∧ s < P
  | 0 => ⟨0, 0, rfl, hP⟩
  | r + 1 => by
    have ⟨q, s, e, h⟩ := div_ex hP r
    cases Nat.eq_or_lt_of_le (show s + 1 ≤ P from h) with
    | inl h1 => exact ⟨q + 1, 0, by rw [e, Nat.add_assoc, h1]; rfl, hP⟩
    | inr h1 => exact ⟨q, s + 1, by rw [e, Nat.add_assoc], h1⟩

theorem top_bit : ∀ r : Nat, 0 < r → ∃ e s, r = 2 ^ e * 1 + s ∧ s < 2 ^ e
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => ⟨0, 0, rfl, Nat.succ_pos 0⟩
  | r + 2, _ => by
    have ⟨e, s, h1, h2⟩ := top_bit (r + 1) (Nat.succ_pos r)
    cases Nat.eq_or_lt_of_le (show s + 1 ≤ 2 ^ e from h2) with
    | inl h => exact ⟨e + 1, 0, by
        show r + 1 + 1 = 2 ^ e * 2 * 1 + 0
        rw [h1, Nat.add_assoc, h]
        nring [2 ^ e], pow2_pos _⟩
    | inr h => exact ⟨e, s + 1, by show r + 1 + 1 = _; rw [h1, Nat.add_assoc], h⟩

theorem cut_scalar {P x y a b : Nat} (ha : a < P) (hb : b < P) (h : P * x + a = P * y + b) : x = y ∧ a = b := by
  have key : ∀ {x y a b : Nat}, a < P → P * x + a = P * y + b → ¬ x < y := by
    intro x y a b ha h hl
    have h1 : P * (x + 1) ≤ P * y := Nat.mul_le_mul_left P hl
    have h2 : P * (x + 1) = P * x + P := rfl
    rw [h2] at h1
    exact absurd ha (fun ha => absurd (show False by lin [P * x, P * y, P, a, b] using ha, h1, h.symm) (fun h => h))
  cases Nat.lt_or_ge x y with
  | inl h1 => exact absurd h1 (key ha h)
  | inr h1 =>
    cases Nat.eq_or_lt_of_le h1 with
    | inr h2 => exact absurd h2 (key hb h.symm)
    | inl h2 =>
      rw [h2] at h
      exact ⟨h2.symm, BalancedGrid.Base.add_left_cancel h⟩

theorem cut_vec (P : Nat) : ∀ (N : Nat) (u v a b : List Nat), u.length = N → v.length = N → a.length = N →
    b.length = N → (∀ y, y ∈ a → y < P) → (∀ y, y ∈ b → y < P) →
    vadd (smul P u) a = vadd (smul P v) b → u = v ∧ a = b
  | 0, [], [], [], [], _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | 0, _ :: _, _, _, _, h, _, _, _, _, _, _ => Nat.noConfusion h
  | 0, _, _ :: _, _, _, _, h, _, _, _, _, _ => Nat.noConfusion h
  | 0, _, _, _ :: _, _, _, _, h, _, _, _, _ => Nat.noConfusion h
  | 0, _, _, _, _ :: _, _, _, _, h, _, _, _ => Nat.noConfusion h
  | _ + 1, [], _, _, _, h, _, _, _, _, _, _ => Nat.noConfusion h
  | _ + 1, _, [], _, _, _, h, _, _, _, _, _ => Nat.noConfusion h
  | _ + 1, _, _, [], _, _, _, h, _, _, _, _ => Nat.noConfusion h
  | _ + 1, _, _, _, [], _, _, _, h, _, _, _ => Nat.noConfusion h
  | N + 1, x :: u, y :: v, a :: as, b :: bs, hu, hv, ha, hb, ka, kb, h => by
    have h2 := cons_inj' (show (P * x + a) :: vadd (smul P u) as = (P * y + b) :: vadd (smul P v) bs from h)
    have s := cut_scalar (ka a (List.Mem.head _)) (kb b (List.Mem.head _)) h2.1
    have r := cut_vec P N u v as bs (Nat.succ.inj hu) (Nat.succ.inj hv) (Nat.succ.inj ha) (Nat.succ.inj hb)
      (fun y hy => ka y (List.Mem.tail _ hy)) (fun y hy => kb y (List.Mem.tail _ hy)) h2.2
    exact ⟨by rw [s.1, r.1], by rw [s.2, r.2]⟩

def Bd (r : Nat) (P : List V) : Prop := ∀ x, x ∈ P → (∀ y, y ∈ x.1 → y ≤ r) ∧ (∀ y, y ∈ x.2 → y ≤ r)

theorem bal_cut {N P : Nat} {g q : V} (hg : g.1.length = N ∧ g.2.length = N) (hq : q.1.length = N ∧ q.2.length = N)
    (h1 : ∀ y, y ∈ q.1 → y < P) (h2 : ∀ y, y ∈ q.2 → y < P) : bal (pad (pdl P g) q) = bal g * bal q := by
  show ind (decide (vadd (smul P g.1) q.1 = vadd (smul P g.2) q.2))
    = ind (decide (g.1 = g.2)) * ind (decide (q.1 = q.2))
  exact Decidable.byCases (p := vadd (smul P g.1) q.1 = vadd (smul P g.2) q.2)
    (fun e => by
      have h := cut_vec P N g.1 g.2 q.1 q.2 hg.1 hg.2 hq.1 hq.2 h1 h2 e
      rw [ind_dec_true e, ind_dec_true h.1, ind_dec_true h.2])
    (fun ne => by
      rw [ind_dec_false ne]
      exact Decidable.byCases (p := g.1 = g.2)
        (fun e1 => by
          rw [ind_dec_false (p := q.1 = q.2) (fun e2 => ne (by rw [e1, e2]))]; rfl)
        (fun n1 => by rw [ind_dec_false n1, Nat.zero_mul]))

theorem ct_mul (P Q : List V) : ct (mulP P Q) = lsum P (fun p => lsum Q (fun q => bal (pad p q))) := ls_mul P Q bal

theorem ct_cut {N P r : Nat} {G Q : List V} (hG : Ln N G) (hQ : Ln N Q) (hB : Bd r Q) (hr : r < P) :
    ct (mulP (dilP P G) Q) = ct G * ct Q := by
  rw [ct_mul, ls_dil]
  show _ = lsum G bal * lsum Q bal
  rw [← lsum_mul_right]
  refine lsum_congr G (fun g hg => ?_)
  rw [← lsum_mul]
  exact lsum_congr Q (fun q hq => bal_cut (hG g hg) (hQ q hq)
    (fun y hy => Nat.lt_of_le_of_lt ((hB q hq).1 y hy) hr) (fun y hy => Nat.lt_of_le_of_lt ((hB q hq).2 y hy) hr))

theorem bd_mul {a b : Nat} {P Q : List V} (hP : Bd a P) (hQ : Bd b Q) : Bd (a + b) (mulP P Q) := fun x hx => by
  have ⟨p, hp, h⟩ := mem_bindL.1 hx
  have ⟨q, hq, e⟩ := mem_map_iff.1 h
  rw [← e]
  exact ⟨vadd_le p.1 q.1 a b (hP p hp).1 (hQ q hq).1, vadd_le p.2 q.2 a b (hP p hp).2 (hQ q hq).2⟩

theorem bd_one (N : Nat) : Bd 0 [zv N] := fun x hx => by
  cases hx with
  | head => exact ⟨fun y hy => by rw [mem_rep hy]; exact Nat.le_refl 0, fun y hy => by rw [mem_rep hy]; exact Nat.le_refl 0⟩
  | tail _ h => exact absurd h (fun h => not_mem_nil h)

theorem bd_pw {N : Nat} {P : List V} (h : Bd 1 P) : ∀ n, Bd n (pw N P n)
  | 0 => bd_one N
  | n + 1 => by
    have h1 : Bd (1 + n) (mulP P (pw N P n)) := bd_mul h (bd_pw h n)
    rw [Nat.add_comm] at h1
    exact h1

theorem ct_one (N : Nat) : ct [zv N] = 1 := by
  have h : bal (zv N) = 1 := ind_dec_true (p := (zv N).1 = (zv N).2) rfl
  show bal (zv N) + 0 = 1
  rw [h]

def Ph (Y : List V) (x : V) : Nat := lsum Y (fun y => bal (pad x y))

theorem ph_ct (X Y : List V) : lsum X (Ph Y) = ct (mulP X Y) := (ct_mul X Y).symm

theorem ls_dil_scl (s c : Nat) (K : List V) (f : V → Nat) :
    lsum (dilP s (sclP c K)) f = c * lsum (dilP s K) f := by
  rw [ls_dil, ls_scl, ls_dil]

theorem dil_zv (s N : Nat) : dilP s [zv N] = [zv N] := by
  show [(smul s (rep N 0), smul s (rep N 0))] = [(rep N 0, rep N 0)]
  rw [smul_rep, Nat.mul_zero]

theorem dv_mul_left {K x : Nat} (y : Nat) (hx : Dv K x) : Dv K (y * x) := by
  rw [Nat.mul_comm]; exact dv_mul_right hx y

def C0 (N : Nat) (A : List V) (r : Nat) : Prop := Dv (2 ^ s2 r) (ct (pw N A r))
def C1 (N : Nat) (A : List V) (r : Nat) : Prop := ∀ (k q : Nat) (G : List V), r < 2 ^ k → Sy N G →
  Dv (2 ^ (s2 r + 1)) (ct (mulP (dilP (2 ^ k) G) (mulP (pw N A (2 ^ k * (q + 1))) (pw N A r))))

theorem T_of {N : Nat} {A : List V} (hA : Sy N A) (hB : Bd 1 A) (r : Nat) (h0 : C0 N A r)
    (h1 : ∀ r', r' < r → C1 N A r') (i t : Nat) (G : List V) (hr : r < 2 ^ (t + (i + 1))) (hG : Sy N G) :
    Dv (2 ^ (s2 r + 1)) (2 ^ (i + 1) * ct (mulP (dilP (2 ^ t) G) (pw N A r))) := by
  have ⟨q, s, e, hs⟩ := div_ex (pow2_pos t) r
  cases q with
  | zero =>
    have e' : r = s := by rw [e]; show 0 + s = s; exact Nat.zero_add s
    rw [ct_cut hG.1 (ln_pw hA.1 r) (bd_pw hB r) (by rw [e']; exact hs)]
    have ⟨c, hc⟩ := h0
    refine ⟨2 ^ i * ct G * c, ?_⟩
    rw [hc]
    show 2 ^ i * 2 * (ct G * (2 ^ s2 r * c)) = 2 ^ s2 r * 2 * (2 ^ i * ct G * c)
    nring [2 ^ i, ct G, 2 ^ s2 r, c]
  | succ q =>
    have hsr : s < r := by
      rw [e]
      have hp : 0 < 2 ^ t * (q + 1) := Nat.mul_pos (pow2_pos t) (Nat.succ_pos q)
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hp) (Nat.le_refl _)
    have ⟨c, hc⟩ := h1 s hsr t q G hs hG
    have e1 : ct (mulP (dilP (2 ^ t) G) (pw N A r))
        = ct (mulP (dilP (2 ^ t) G) (mulP (pw N A (2 ^ t * (q + 1))) (pw N A s))) := by
      rw [e]; exact ct_congr (mul_congr (EQ.rfl' _) (pw_add hA.1 s (2 ^ t * (q + 1))))
    have hq : q + 1 < 2 ^ (i + 1) := by
      cases Nat.lt_or_ge (q + 1) (2 ^ (i + 1)) with
      | inl h => exact h
      | inr h =>
        have h2 := Nat.mul_le_mul_left (2 ^ t) h
        rw [← pow2_add] at h2
        have h3 : 2 ^ t * (q + 1) ≤ r := by rw [e]; exact Nat.le_add_right _ _
        exact absurd (Nat.lt_of_lt_of_le hr (Nat.le_trans h2 h3)) (Nat.lt_irrefl r)
    have ⟨d, hd⟩ := Nat.le.dest (s2_le_of_lt (i + 1) (q + 1) hq)
    have es : s2 r = s2 (q + 1) + s2 s := by rw [e]; exact s2_split t (q + 1) s hs
    refine ⟨2 ^ d * c, ?_⟩
    rw [e1, hc, ← hd, es, pow2_add, pow2_add, pow2_add, pow2_add]
    nring [2 ^ s2 (q + 1), 2 ^ d, 2 ^ s2 s, 2 ^ 1, c]

theorem main_step {N : Nat} {A : List V} (hA : Sy N A) (hB : Bd 1 A)
    (h2 : ∀ X, Sy N X → Dv 2 (ct (mulP A X))) (r : Nat) (ih : ∀ r', r' < r → C0 N A r' ∧ C1 N A r') :
    C0 N A r ∧ C1 N A r := by
  have h0 : C0 N A r := by
    cases Nat.eq_or_lt_of_le (Nat.zero_le r) with
    | inl e => rw [← e]; exact ⟨_, (Nat.one_mul _).symm⟩
    | inr hp =>
      have ⟨e, s, hr, hs⟩ := top_bit r hp
      have hsr : s < r := by
        rw [hr, Nat.mul_one]
        exact Nat.lt_add_of_pos_left (pow2_pos e)
      have h := (ih s hsr).2 e 0 [zv N] hs (sy_one N)
      have e1 : ct (mulP (dilP (2 ^ e) [zv N]) (mulP (pw N A (2 ^ e * (0 + 1))) (pw N A s))) = ct (pw N A r) := by
        rw [dil_zv, hr]
        exact ct_congr ((one_mul' (ln_mul (ln_pw hA.1 _) (ln_pw hA.1 s))).trans' (pw_add hA.1 s (2 ^ e * 1)).symm')
      rw [e1] at h
      show Dv (2 ^ s2 r) (ct (pw N A r))
      have es : s2 r = s2 s + 1 := by
        rw [hr, s2_split e 1 s hs, Nat.add_comm]; rfl
      rw [es]; exact h
  refine ⟨h0, fun k q G hr hG => ?_⟩
  have hT := T_of hA hB r h0 (fun r' h => (ih r' h).2)
  have hY : ∀ X : List V, ct (mulP (dilP (2 ^ k) G) (mulP X (pw N A r)))
      = lsum X (Ph (mulP (dilP (2 ^ k) G) (pw N A r))) := fun X => by
    rw [ph_ct]
    exact ct_congr (((mul_assoc' (dilP (2 ^ k) G) X (pw N A r)).symm'.trans'
      (mul_congr (mul_comm' _ X) (EQ.rfl' _))).trans' (mul_assoc' X _ _))
  rw [hY, pw_sq hA.1 (q + 1) k]
  have ⟨C, hC⟩ := tele (sq (pw N A (q + 1))) (fun i => sclP (2 ^ (i + 1)) (Kf (pw N A (q + 1)) i))
    (fun i f => by rw [sq_step, ls_scl]) (2 ^ (s2 r + 1)) k (Ph (mulP (dilP (2 ^ k) G) (pw N A r)))
    (fun i t e => by
      rw [ls_dil_scl, ph_ct]
      have hK := sy_Kf (sy_pw hA (q + 1)) i
      have e1 : ct (mulP (dilP (2 ^ t) (Kf (pw N A (q + 1)) i)) (mulP (dilP (2 ^ k) G) (pw N A r)))
          = ct (mulP (dilP (2 ^ t) (mulP (Kf (pw N A (q + 1)) i) (dilP (2 ^ (i + 1)) G))) (pw N A r)) := by
        have e2 : 2 ^ k = 2 ^ t * 2 ^ (i + 1) := by rw [← e, Nat.add_comm (i + 1) t, pow2_add]
        rw [e2]
        exact ct_congr ((mul_congr (EQ.rfl' _) (mul_congr (dil_dil _ _ G).symm' (EQ.rfl' _))).trans'
          ((mul_assoc' _ _ _).symm'.trans' (mul_congr (dil_mul _ _ _).symm' (EQ.rfl' _))))
      rw [e1]
      exact hT i t _ (by rw [← Nat.add_comm (i + 1) t, e]; exact hr) (sy_mul hK (sy_dil _ hG)))
  rw [hC]
  refine dv_add ?_ ⟨C, rfl⟩
  rw [ph_ct]
  have e3 : ct (mulP (dilP (2 ^ k) (pw N A (q + 1))) (mulP (dilP (2 ^ k) G) (pw N A r)))
      = ct (mulP (dilP (2 ^ k) (mulP A (mulP (pw N A q) G))) (pw N A r)) :=
    ct_congr ((mul_assoc' _ _ _).symm'.trans' (mul_congr
      ((dil_mul _ _ _).symm'.trans' (dil_congr _ (mul_assoc' A (pw N A q) G))) (EQ.rfl' _)))
  show Dv _ (ct (mulP (dilP (2 ^ k) (pw N A (q + 1))) (mulP (dilP (2 ^ k) G) (pw N A r))))
  rw [e3]
  have hS := sy_mul (sy_pw hA q) hG
  rw [ct_cut (sy_mul hA hS).1 (ln_pw hA.1 r) (bd_pw hB r) hr]
  have ⟨c, hc⟩ := h2 _ hS
  have ⟨d, hd⟩ := h0
  refine ⟨c * d, ?_⟩
  rw [hc, hd]
  show 2 * c * (2 ^ s2 r * d) = 2 ^ s2 r * 2 * (c * d)
  nring [c, d, 2 ^ s2 r]

theorem main_all {N : Nat} {A : List V} (hA : Sy N A) (hB : Bd 1 A)
    (h2 : ∀ X, Sy N X → Dv 2 (ct (mulP A X))) : ∀ M r : Nat, r < M → C0 N A r ∧ C1 N A r
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | M + 1, r, h => main_step hA hB h2 r (fun r' h' =>
      main_all hA hB h2 M r' (Nat.lt_of_lt_of_le h' (Nat.le_of_succ_le_succ h)))

def Ab (E : List V) : List V := mulP E (barP E)

theorem bar_Ab (E : List V) : EQ (barP (Ab E)) (Ab E) :=
  (bar_mul E (barP E)).trans' ((mul_congr (EQ.rfl' _) (bar_bar E)).trans' (mul_comm' _ _))

theorem bar_pw (N : Nat) {A : List V} (h : EQ (barP A) A) : ∀ n, EQ (barP (pw N A n)) (pw N A n)
  | 0 => fun _ => rfl
  | n + 1 => (bar_mul A (pw N A n)).trans' (mul_congr h (bar_pw N h n))

def Se (E : List V) (i : Nat) : List V := mulP (sq E i) (barP (sq E i))

def Zi (E : List V) (i : Nat) : List V := mulP (Kf E i) (barP (dilP 2 (sq E i)))

def Ri (E : List V) (i : Nat) : List V :=
  sclP (2 ^ (i + 1)) ((Zi E i ++ barP (Zi E i)) ++ sclP (2 ^ (i + 1)) (mulP (Kf E i) (barP (Kf E i))))

theorem ls_Ri (E : List V) (i : Nat) (f : V → Nat) : lsum (Ri E i) f = 2 ^ (i + 1) *
    ((lsum (Zi E i) f + lsum (barP (Zi E i)) f) + 2 ^ (i + 1) * lsum (mulP (Kf E i) (barP (Kf E i))) f) := by
  unfold Ri
  rw [ls_scl, lsum_append, lsum_append, ls_scl]

theorem Se_step (E : List V) (i : Nat) (f : V → Nat) :
    lsum (Se E (i + 1)) f = lsum (dilP 2 (Se E i)) f + lsum (Ri E i) f := by
  have hb : ∀ f, lsum (barP (sq E (i + 1))) f
      = lsum (barP (dilP 2 (sq E i))) f + 2 ^ (i + 1) * lsum (barP (Kf E i)) f := fun f => by
    rw [ls_bar, sq_step, ls_bar, ls_bar]
  have h := ls_mul_split (sq_step E i) hb f
  have e1 : lsum (mulP (dilP 2 (sq E i)) (barP (dilP 2 (sq E i)))) f = lsum (dilP 2 (Se E i)) f :=
    ((mul_congr (EQ.rfl' _) (bar_dil 2 (sq E i))).trans' (dil_mul 2 (sq E i) (barP (sq E i))).symm') f
  have e2 : lsum (mulP (dilP 2 (sq E i)) (barP (Kf E i))) f = lsum (barP (Zi E i)) f :=
    ((mul_comm' _ _).trans' ((bar_mul (Kf E i) (barP (dilP 2 (sq E i)))).trans'
      (mul_congr (EQ.rfl' _) (bar_bar _))).symm') f
  show lsum (mulP (sq E (i + 1)) (barP (sq E (i + 1)))) f = _
  rw [h, e1, e2, ls_Ri]
  show _ = _ + 2 ^ (i + 1) * ((lsum (mulP (Kf E i) (barP (dilP 2 (sq E i)))) f + lsum (barP (Zi E i)) f) + _)
  nring [lsum (dilP 2 (Se E i)) f, 2 ^ (i + 1), lsum (barP (Zi E i)) f,
    lsum (mulP (Kf E i) (barP (dilP 2 (sq E i)))) f, lsum (mulP (Kf E i) (barP (Kf E i))) f]

theorem sq_Ab (E : List V) (k : Nat) : EQ (sq (Ab E) k) (Se E k) :=
  (sq_mul E (barP E) k).trans' (mul_congr (EQ.rfl' _) (sq_bar E k))

theorem pw_one {N : Nat} {A : List V} (h : Ln N A) : EQ (pw N A 1) A := mul_one' h

theorem top_cong {N : Nat} {E : List V} (hE : Sy N E) (hB : Bd 1 (Ab E)) (e r D : Nat) (hr : r < 2 ^ e)
    (hD : ∀ i t, i + 1 + t = e → Dv D (lsum (dilP (2 ^ t) (Ri E i)) (Ph (pw N (Ab E) r)))) :
    ∃ C, ct (pw N (Ab E) (2 ^ e * 1 + r)) = ct (Ab E) * ct (pw N (Ab E) r) + D * C := by
  have hA : Sy N (Ab E) := sy_mul hE (sy_bar hE)
  have ⟨C, hC⟩ := tele (Se E) (Ri E) (Se_step E) D e (Ph (pw N (Ab E) r)) hD
  refine ⟨C, ?_⟩
  have e1 : ct (pw N (Ab E) (2 ^ e * 1 + r)) = lsum (Se E e) (Ph (pw N (Ab E) r)) := by
    rw [ph_ct]
    exact ct_congr ((pw_add hA.1 r (2 ^ e * 1)).trans' (mul_congr
      ((pw_sq hA.1 1 e).trans' ((sq_congr (pw_one hA.1) e).trans' (sq_Ab E e))) (EQ.rfl' _)))
  rw [e1, hC, ph_ct]
  show ct (mulP (dilP (2 ^ e) (Ab E)) (pw N (Ab E) r)) + D * C = _
  rw [ct_cut hA.1 (ln_pw hA.1 r) (bd_pw hB r) hr]

theorem exact1 {N : Nat} {E : List V} (hE : Sy N E) (hB : Bd 1 (Ab E))
    (h2 : ∀ X, Sy N X → Dv 2 (ct (mulP (Ab E) X))) (ha : V2 (ct (Ab E)) 1) :
    ∀ M n : Nat, n < M → V2 (ct (pw N (Ab E) n)) (s2 n)
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | M + 1, n, h => by
    have hA : Sy N (Ab E) := sy_mul hE (sy_bar hE)
    cases Nat.eq_or_lt_of_le (Nat.zero_le n) with
    | inl e =>
      rw [← e]
      have e1 : ct (pw N (Ab E) 0) = 1 := ct_one N
      rw [e1]; exact V2_odd 0
    | inr hp =>
      have ⟨e, r, hn, hr⟩ := top_bit n hp
      have hrn : r < n := by
        rw [hn, Nat.mul_one]; exact Nat.lt_add_of_pos_left (pow2_pos e)
      have ih := exact1 hE hB h2 ha M r (Nat.lt_of_lt_of_le hrn (Nat.le_of_succ_le_succ h))
      have hm := main_all hA hB h2
      have hT := T_of hA hB r (hm (r + 1) r (Nat.lt_succ_self r)).1 (fun r' h' => (hm r r' h').2)
      have ⟨C, hC⟩ := top_cong hE hB e r (2 ^ (s2 r + 2)) hr (fun i t hit => by
        have hr' : r < 2 ^ (t + (i + 1)) := by rw [Nat.add_comm t (i + 1), hit]; exact hr
        have hK := sy_Kf hE i
        have hZ : Sy N (Zi E i) := sy_mul hK (sy_bar (sy_dil 2 (sy_sq hE i)))
        have ⟨c1, h1⟩ := hT i t (Zi E i) hr' hZ
        have ⟨c2, h3⟩ := hT i t (mulP (Kf E i) (barP (Kf E i))) hr' (sy_mul hK (sy_bar hK))
        have hbar : lsum (dilP (2 ^ t) (barP (Zi E i))) (Ph (pw N (Ab E) r))
            = lsum (dilP (2 ^ t) (Zi E i)) (Ph (pw N (Ab E) r)) := by
          rw [ph_ct, ph_ct, ← ct_bar (mulP (dilP (2 ^ t) (Zi E i)) (pw N (Ab E) r))]
          exact ct_congr ((mul_congr (bar_dil _ _).symm' (bar_pw N (bar_Ab E) r).symm').trans' (bar_mul _ _).symm')
        have hRi : lsum (dilP (2 ^ t) (Ri E i)) (Ph (pw N (Ab E) r)) = 2 ^ (i + 1) *
            ((lsum (dilP (2 ^ t) (Zi E i)) (Ph (pw N (Ab E) r)) + lsum (dilP (2 ^ t) (barP (Zi E i))) (Ph (pw N (Ab E) r)))
              + 2 ^ (i + 1) * lsum (dilP (2 ^ t) (mulP (Kf E i) (barP (Kf E i)))) (Ph (pw N (Ab E) r))) := by
          rw [ls_dil, ls_Ri, ls_dil, ls_dil, ls_dil]
        rw [hRi, hbar]
        rw [← ph_ct] at h1 h3
        refine ⟨c1 + 2 ^ i * c2, ?_⟩
        rw [h3, Nat.mul_add, Nat.mul_add, h1]
        show 2 ^ (s2 r) * 2 * c1 + 2 ^ s2 r * 2 * c1 + 2 ^ i * 2 * (2 ^ s2 r * 2 * c2)
          = 2 ^ s2 r * 2 * 2 * (c1 + 2 ^ i * c2)
        nring [2 ^ s2 r, 2 ^ i, c1, c2])
      have es : s2 n = 1 + s2 r := by rw [hn, s2_split e 1 r hr]; rfl
      rw [hn, hC, ← hn, es]
      exact V2_add_high (V2_mul ha ih) (by rw [Nat.add_comm 1 (s2 r)]; exact Nat.lt_succ_self _) C

theorem exact0 {N : Nat} {E : List V} (hE : Sy N E) (hB : Bd 1 (Ab E)) (ha : V2 (ct (Ab E)) 0) :
    ∀ M n : Nat, n < M → V2 (ct (pw N (Ab E) n)) 0
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | M + 1, n, h => by
    cases Nat.eq_or_lt_of_le (Nat.zero_le n) with
    | inl e =>
      rw [← e]
      have e1 : ct (pw N (Ab E) 0) = 1 := ct_one N
      rw [e1]; exact V2_odd 0
    | inr hp =>
      have ⟨e, r, hn, hr⟩ := top_bit n hp
      have hrn : r < n := by
        rw [hn, Nat.mul_one]; exact Nat.lt_add_of_pos_left (pow2_pos e)
      have ih := exact0 hE hB ha M r (Nat.lt_of_lt_of_le hrn (Nat.le_of_succ_le_succ h))
      have ⟨C, hC⟩ := top_cong hE hB e r 2 hr (fun i t _ => by
        rw [ls_dil, ls_Ri]
        show Dv 2 (2 ^ i * 2 * _)
        rw [Nat.mul_comm (2 ^ i) 2, BalancedGrid.Base.mul_assoc]
        exact ⟨_, rfl⟩)
      rw [hn, hC]
      exact V2_add_high (k := 1) (V2_mul ha ih) (Nat.lt_succ_self 0) C

end BalancedGrid.SmallGap
