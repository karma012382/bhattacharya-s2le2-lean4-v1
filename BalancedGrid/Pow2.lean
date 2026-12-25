import BalancedGrid.Norm

/-!
# BalancedGrid.Pow2: Involution proof that `D (2 ^ k) n` is odd, establishing `v_2(B(2^k, n)) = s_2(n)` (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

theorem ind_cons_eq {α : Type} [DecidableEq α] (a b : α) (l l' : List α) :
    ind (decide (a :: l = b :: l')) = ind (decide (a = b)) * ind (decide (l = l')) := by
  exact Decidable.byCases (p := a = b)
    (fun e1 => Decidable.byCases (p := l = l')
      (fun e2 => by rw [ind_dec_true (by rw [e1, e2]), ind_dec_true e1, ind_dec_true e2])
      (fun e2 => by
        rw [ind_dec_false (fun e => e2 (cons_inj' e).2), ind_dec_false e2, Nat.mul_zero]))
    (fun e1 => by rw [ind_dec_false (fun e => e1 (cons_inj' e).1), ind_dec_false e1, Nat.zero_mul])

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : ∀ (l : List α), (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | a :: l => by show g (f a) :: (l.map f).map g = g (f a) :: l.map _; rw [map_map' f g l]

theorem split_col {n : Nat} {c : List Bool} (h : c.length = 2 * n) :
    (takeL n c).length = n ∧ (dropL n c).length = n ∧ takeL n c ++ dropL n c = c := by
  have hle : n ≤ c.length := by rw [h, Nat.two_mul]; lin [n]
  have h1 := length_take n c hle
  have h3 := congrArg List.length (take_drop n c)
  rw [length_append, h1, h, Nat.two_mul] at h3
  exact ⟨h1, add_left_cancel h3, take_drop n c⟩

theorem negL_rep (b : Bool) : ∀ n : Nat, negL (rep n b) = rep n (!b)
  | 0 => rfl
  | n + 1 => by show (!b) :: negL (rep n b) = (!b) :: rep n (!b); rw [negL_rep b n]

theorem zipApp_map {α : Type} (f g : α → List Bool) :
    ∀ (A : List α), zipApp (A.map f) (A.map g) = A.map (fun c => f c ++ g c)
  | [] => rfl
  | a :: A => by show (f a ++ g a) :: zipApp (A.map f) (A.map g) = _; rw [zipApp_map f g A]; rfl

theorem kap_zero_len : ∀ (w : List (List Bool)), kap 0 w = []
  | [] => rfl
  | c :: w => by
    show vadd (bv c) (kap 0 w) = []
    rw [kap_zero_len w]
    cases bv c <;> rfl

def iota (n : Nat) (c : List Bool) : List Bool := negL (dropL n c) ++ negL (takeL n c)

def dbl (x : List Bool) : List Bool := x ++ negL x

theorem iota_app {n : Nat} {x : List Bool} (y : List Bool) (hx : x.length = n) :
    iota n (x ++ y) = negL y ++ negL x := by
  unfold iota
  rw [← hx, drop_append, take_append]

theorem iota_cols {n : Nat} {c : List Bool} (hc : c ∈ cols n) : iota n c ∈ cols n := by
  have h := mem_cols.1 hc
  have ⟨h1, h2, h3⟩ := split_col h.1
  refine mem_cols.2 ⟨?_, ?_⟩
  · show (negL (dropL n c) ++ negL (takeL n c)).length = 2 * n
    rw [length_append, length_negL, length_negL, h1, h2, Nat.two_mul]
  · show cntT (negL (dropL n c) ++ negL (takeL n c)) = n
    have a1 := cntT_negL (dropL n c)
    have a2 := cntT_negL (takeL n c)
    have a3 := h.2
    rw [← h3, cntT_append] at a3
    rw [h2] at a1
    rw [h1] at a2
    rw [cntT_append]
    exact Nat.le_antisymm
      (by lin [cntT (negL (dropL n c)), cntT (negL (takeL n c)), cntT (dropL n c), cntT (takeL n c), n]
        using a1, a2, a3.symm)
      (by lin [cntT (negL (dropL n c)), cntT (negL (takeL n c)), cntT (dropL n c), cntT (takeL n c), n]
        using a1.symm, a2.symm, a3)

theorem iota_iota {n : Nat} {c : List Bool} (hc : c.length = 2 * n) : iota n (iota n c) = c := by
  have ⟨h1, h2, h3⟩ := split_col hc
  show iota n (negL (dropL n c) ++ negL (takeL n c)) = c
  rw [iota_app _ (by rw [length_negL, h2]), negL_negL, negL_negL, h3]

theorem iota_r0 (n : Nat) : iota n (r0 n) = r0 n := by
  show iota n (rep n true ++ rep n false) = r0 n
  rw [iota_app _ (length_rep true n), negL_rep, negL_rep]
  rfl

def Pm (n m : Nat) (A : List (List Bool)) : Bool :=
  hdIs (r0 n) A && decide (kap (2 * n) A = rep (2 * n) m)

theorem kap_halves (n : Nat) (A : List (List Bool)) (hA : ColsLen (2 * n) A) :
    kap (2 * n) A = kap n (A.map (takeL n)) ++ kap n (A.map (dropL n)) ∧
    kap (2 * n) (A.map (iota n)) = kap n ((A.map (dropL n)).map negL) ++ kap n ((A.map (takeL n)).map negL) := by
  have hX : ColsLen n (A.map (takeL n)) := fun c hc => by
    have ⟨c', hc', e⟩ := mem_map_iff.1 hc
    rw [← e]; exact (split_col (hA c' hc')).1
  have hY : ColsLen n (A.map (dropL n)) := fun c hc => by
    have ⟨c', hc', e⟩ := mem_map_iff.1 hc
    rw [← e]; exact (split_col (hA c' hc')).2.1
  have e1 : A = zipApp (A.map (takeL n)) (A.map (dropL n)) := by
    rw [zipApp_map]
    exact (map_id_of A (fun c _ => take_drop n c)).symm
  have e2 : A.map (iota n) = zipApp ((A.map (dropL n)).map negL) ((A.map (takeL n)).map negL) := by
    rw [map_map', map_map', zipApp_map]
    rfl
  have e3 : 2 * n = n + n := Nat.two_mul n
  refine ⟨?_, ?_⟩
  · rw [e3]
    conv => lhs; rw [e1]
    exact kap_zipApp n n _ _ (by rw [length_map, length_map]) hX hY
  · rw [e2, e3]
    exact kap_zipApp n n _ _ (by rw [length_map, length_map, length_map, length_map])
      (colsLen_negL hY) (colsLen_negL hX)

theorem Pm_iota (n M : Nat) (A : List (List Bool)) (hA : A ∈ words (cols n) (2 * M))
    (hP : Pm n M A = true) : Pm n M (A.map (iota n)) = true := by
  have hc := colsLen_of_words hA
  have hl := length_of_words hA
  have hP1 : hdIs (r0 n) A = true ∧ decide (kap (2 * n) A = rep (2 * n) M) = true := by
    cases bool_cases (hdIs (r0 n) A) with
    | inl h => rw [Pm, h] at hP; exact ⟨h, hP⟩
    | inr h => rw [Pm, h] at hP; exact absurd hP (fun e => Bool.noConfusion e)
  have hk := of_decide_eq_true hP1.2
  have ⟨hkh, k2⟩ := kap_halves n A hc
  have e3 : rep (2 * n) M = rep n M ++ rep n M := by rw [Nat.two_mul, rep_add']
  rw [hkh, e3] at hk
  have hX : ColsLen n (A.map (takeL n)) := fun c hc' => by
    have ⟨c', hc'', e⟩ := mem_map_iff.1 hc'
    rw [← e]; exact (split_col (hc c' hc'')).1
  have hY : ColsLen n (A.map (dropL n)) := fun c hc' => by
    have ⟨c', hc'', e⟩ := mem_map_iff.1 hc'
    rw [← e]; exact (split_col (hc c' hc'')).2.1
  have hs := append_inj' (by rw [length_kap n _ hX, length_rep]) hk
  have nX := kap_negL n _ hX
  have nY := kap_negL n _ hY
  rw [length_map, hl, hs.1, Nat.two_mul] at nX
  rw [length_map, hl, hs.2, Nat.two_mul] at nY
  have cX := vadd_cancel n _ M (length_kap n _ (colsLen_negL hX)) nX
  have cY := vadd_cancel n _ M (length_kap n _ (colsLen_negL hY)) nY
  have hd : hdIs (r0 n) (A.map (iota n)) = true := by
    cases A with
    | nil => exact absurd hP1.1 (fun e => Bool.noConfusion e)
    | cons c A' =>
      show decide (iota n c = r0 n) = true
      have hc0 : c = r0 n := of_decide_eq_true hP1.1
      rw [hc0, iota_r0]
      exact decide_eq_true rfl
  show (hdIs (r0 n) (A.map (iota n)) && decide (kap (2 * n) (A.map (iota n)) = rep (2 * n) M)) = true
  rw [hd, k2, cY, cX, e3]
  exact decide_eq_true rfl

theorem dbl_inj {x y : List Bool} (h : x.length = y.length) (e : dbl x = dbl y) : x = y :=
  (append_inj' h e).1

theorem fix_letters (n : Nat) (G : List Bool → Nat) :
    lsum (cols n) (fun c => ind (decide (iota n c = c)) * G c) = lsum (allBits n) (fun x => G (dbl x)) := by
  have e1 : lsum (cols n) (fun c => ind (decide (iota n c = c)) * G c)
      = lsum ((cols n).filter (fun c => decide (iota n c = c))) G := (lsum_filter _ _ _).symm
  have e2 : lsum (allBits n) (fun x => G (dbl x)) = lsum ((allBits n).map dbl) G := (lsum_map _ _ _).symm
  rw [e1, e2]
  refine lsum_perm G _ _ (nodup_filter _ (nodup_cols n))
    (nodup_map (fun x hx y hy e => dbl_inj (by rw [length_of_words hx, length_of_words hy]) e)
      (nodup_words nodup_bits n)) (fun c => ⟨fun h => ?_, fun h => ?_⟩)
  · have h2 := mem_filter_iff.1 h
    have hc := mem_cols.1 h2.1
    have hfix := of_decide_eq_true h2.2
    have ⟨h1, h3, h4⟩ := split_col hc.1
    have e1 : iota n c = negL (dropL n c) ++ negL (takeL n c) := rfl
    rw [e1] at hfix
    conv at hfix => rhs; rw [← h4]
    have e2 := append_inj' (by rw [length_negL, h1, h3]) hfix
    refine mem_map_iff.2 ⟨takeL n c, mem_allBits h1, ?_⟩
    show takeL n c ++ negL (takeL n c) = c
    conv => rhs; rw [← h4]
    rw [← e2.2]
  · have ⟨x, hx, e⟩ := mem_map_iff.1 h
    have hxl := length_of_words hx
    rw [← e]
    refine mem_filter_iff.2 ⟨mem_cols.2 ⟨?_, ?_⟩, decide_eq_true ?_⟩
    · show (x ++ negL x).length = 2 * n
      rw [length_append, length_negL, hxl, Nat.two_mul]
    · show cntT (x ++ negL x) = n
      rw [cntT_append, Nat.add_comm, cntT_negL, hxl]
    · show iota n (x ++ negL x) = x ++ negL x
      rw [iota_app _ hxl, negL_negL]

theorem fix_sum (n : Nat) : ∀ (L : Nat) (g : List (List Bool) → Nat),
    lsum (words (cols n) L) (fun A => ind (decide (A.map (iota n) = A)) * g A)
      = lsum (words (allBits n) L) (fun z => g (z.map dbl))
  | 0, g => by show ind (decide (([] : List (List Bool)) = [])) * g [] + 0 = g [] + 0; rw [ind_dec_true rfl, Nat.one_mul]
  | L + 1, g => by
    rw [lsum_words_succ, lsum_words_succ]
    show lsum (cols n) (fun c => lsum (words (cols n) L)
      (fun w => ind (decide (iota n c :: w.map (iota n) = c :: w)) * g (c :: w))) = _
    rw [lsum_congr (cols n) (g := fun c => ind (decide (iota n c = c)) *
      lsum (words (cols n) L) (fun w => ind (decide (w.map (iota n) = w)) * g (c :: w))) (fun c _ => by
        rw [← lsum_mul]
        refine lsum_congr _ (fun w _ => ?_)
        rw [ind_cons_eq]
        nring [ind (decide (iota n c = c)), ind (decide (w.map (iota n) = w)), g (c :: w)])]
    rw [lsum_congr (cols n) (g := fun c => ind (decide (iota n c = c)) *
      lsum (words (allBits n) L) (fun z => g (c :: z.map dbl))) (fun c _ => by
        rw [fix_sum n L (fun w => g (c :: w))])]
    exact fix_letters n (fun c => lsum (words (allBits n) L) (fun z => g (c :: z.map dbl)))

def E (n m : Nat) : Nat :=
  lsum (words (allBits n) (2 * m)) (fun z => ind (hdIs (rep n true) z && decide (kap n z = rep n m)))

def E1 (m : Nat) : Nat :=
  lsum (words [false, true] (2 * m)) (fun h => ind (hdIs true h && decide (cntT h = m)))

theorem map_dbl_zip : ∀ (z : List (List Bool)), z.map dbl = zipApp z (z.map negL)
  | [] => rfl
  | x :: z => by show dbl x :: z.map dbl = (x ++ negL x) :: zipApp z (z.map negL); rw [map_dbl_zip z]; rfl

theorem Pm_dbl (n M : Nat) (z : List (List Bool)) (hz : z ∈ words (allBits n) (2 * (M + 1))) :
    Pm n (M + 1) (z.map dbl) = (hdIs (rep n true) z && decide (kap n z = rep n (M + 1))) := by
  have hl := length_of_words hz
  have hc : ColsLen n z := fun c hc => length_of_words (letter_of_words hz c hc)
  have e0 : z.map dbl = zipApp z (z.map negL) := map_dbl_zip z
  have hk : kap (2 * n) (z.map dbl) = kap n z ++ kap n (z.map negL) := by
    rw [e0, Nat.two_mul]
    exact kap_zipApp n n _ _ (by rw [length_map]) hc (colsLen_negL hc)
  have e3 : rep (2 * n) (M + 1) = rep n (M + 1) ++ rep n (M + 1) := by rw [Nat.two_mul, rep_add']
  have hkap : decide (kap (2 * n) (z.map dbl) = rep (2 * n) (M + 1)) = decide (kap n z = rep n (M + 1)) := by
    rw [hk, e3]
    exact Decidable.byCases (p := kap n z = rep n (M + 1))
      (fun e => by
        have nz := kap_negL n z hc
        rw [hl, e] at nz
        have nz' : vadd (kap n (z.map negL)) (rep n (M + 1)) = rep n ((M + 1) + (M + 1)) := by
          rw [nz, Nat.two_mul]
        rw [e, vadd_cancel n _ (M + 1) (length_kap n _ (colsLen_negL hc)) nz', decide_eq_true rfl,
          decide_eq_true rfl])
      (fun ne => by
        rw [decide_eq_false ne, decide_eq_false (fun e => ne
          (append_inj' (by rw [length_kap n z hc, length_rep]) e).1)])
  unfold Pm
  rw [hkap]
  cases z with
  | nil => rfl
  | cons x z' =>
    show (decide (dbl x = r0 n) && _) = (decide (x = rep n true) && _)
    have hx : x.length = n := hc x (List.Mem.head _)
    have er : r0 n = dbl (rep n true) := by
      show rep n true ++ rep n false = rep n true ++ negL (rep n true)
      rw [negL_rep]; rfl
    have hd : decide (dbl x = r0 n) = decide (x = rep n true) := by
      rw [er]
      exact Decidable.byCases (p := x = rep n true)
        (fun e => by rw [e, decide_eq_true rfl, decide_eq_true rfl])
        (fun ne => by
          rw [decide_eq_false ne, decide_eq_false (fun e => ne (dbl_inj (by rw [hx, length_rep]) e))])
    rw [hd]

theorem lsum_words_unit : ∀ (L : Nat) (f : List (List Bool) → Nat),
    lsum (words [([] : List Bool)] L) f = f (rep L [])
  | 0, _ => Nat.add_zero _
  | L + 1, f => by
    rw [lsum_words_succ]
    show lsum (words [[]] L) (fun w => f ([] :: w)) + 0 = f ([] :: rep L [])
    rw [lsum_words_unit L (fun w => f ([] :: w)), Nat.add_zero]

theorem E_zero (M : Nat) : E 0 (M + 1) = 1 := by
  unfold E
  show lsum (words [[]] (2 * M + 1 + 1)) _ = 1
  rw [lsum_words_unit]
  show ind (decide (([] : List Bool) = []) && decide (kap 0 (rep (2 * M + 1 + 1) []) = [])) = 1
  rw [kap_zero_len, decide_eq_true rfl]
  rfl

theorem hd_zipC (n : Nat) : ∀ (h : List Bool) (t : List (List Bool)), h.length = t.length →
    ind (hdIs (true :: rep n true) (zipC h t)) = ind (hdIs true h) * ind (hdIs (rep n true) t)
  | [], [], _ => rfl
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e
  | b :: _, x :: _, _ => ind_cons_eq b true x (rep n true)

theorem kap_zipC (n : Nat) : ∀ (h : List Bool) (t : List (List Bool)), h.length = t.length → ColsLen n t →
    kap (n + 1) (zipC h t) = cntT h :: kap n t
  | [], [], _, _ => rfl
  | [], _ :: _, e, _ => Nat.noConfusion e
  | _ :: _, [], e, _ => Nat.noConfusion e
  | b :: h, x :: t, e, hc => by
    show vadd (ind b :: bv x) (kap (n + 1) (zipC h t)) = (ind b + cntT h) :: kap n (x :: t)
    rw [kap_zipC n h t (Nat.succ.inj e) (colsLen_tail hc)]
    rfl

theorem E_succ (n m : Nat) : E (n + 1) m = E1 m * E n m := by
  unfold E E1
  show lsum (words (words [false, true] (n + 1)) (2 * m)) _ = _
  rw [lsum_words_zip, ← lsum_mul_right]
  refine lsum_congr _ (fun h hh => ?_)
  rw [← lsum_mul]
  refine lsum_congr _ (fun t ht => ?_)
  have hl : h.length = t.length := by rw [length_of_words hh, length_of_words ht]
  have hc : ColsLen n t := fun c hc => length_of_words (letter_of_words ht c hc)
  rw [ind_and]
  show ind (hdIs (true :: rep n true) (zipC h t)) * ind (decide (kap (n + 1) (zipC h t) = m :: rep n m)) = _
  rw [hd_zipC n h t hl, kap_zipC n h t hl hc, ind_cons_eq, ind_and, ind_and]
  nring [ind (hdIs true h), ind (hdIs (rep n true) t), ind (decide (cntT h = m)), ind (decide (kap n t = rep n m))]

theorem E_pow (M : Nat) : ∀ n : Nat, E n (M + 1) = E1 (M + 1) ^ n
  | 0 => E_zero M
  | n + 1 => by
    rw [E_succ, E_pow M n]
    show E1 (M + 1) * E1 (M + 1) ^ n = E1 (M + 1) ^ n * E1 (M + 1)
    exact Nat.mul_comm _ _

theorem negL_eq_map : ∀ (h : List Bool), negL h = h.map not
  | [] => rfl
  | b :: h => by show (!b) :: negL h = (!b) :: h.map not; rw [negL_eq_map h]

theorem E1_double (M : Nat) : 2 * E1 (M + 1) = choose (2 * (M + 1)) (M + 1) := by
  rw [← count_bits]
  rw [lsum_split (hdIs true) _ (words [false, true] (2 * (M + 1)))]
  have e1 : lsum (words [false, true] (2 * (M + 1)))
      (fun h => ind (hdIs true h) * ind (decide (cntT h = M + 1))) = E1 (M + 1) := by
    unfold E1
    exact lsum_congr _ (fun h _ => (ind_and _ _).symm)
  have e2 : lsum (words [false, true] (2 * (M + 1)))
      (fun h => ind (!hdIs true h) * ind (decide (cntT h = M + 1))) = E1 (M + 1) := by
    unfold E1
    rw [← lsum_words_map [false, true] nodup_bits not (fun b _ => mem_bits _)
      (fun x _ y _ e => by cases x <;> cases y <;> first | rfl | exact absurd e (fun e => Bool.noConfusion e))]
    refine lsum_congr _ (fun h hh => ?_)
    have hl := length_of_words hh
    cases h with
    | nil => exact Nat.noConfusion hl
    | cons b h' =>
      rw [← negL_eq_map, ind_and]
      have hc := cntT_negL (b :: h')
      rw [hl] at hc
      have hcnt : ind (decide (cntT (negL (b :: h')) = M + 1)) = ind (decide (cntT (b :: h') = M + 1)) := by
        exact Decidable.byCases (p := cntT (b :: h') = M + 1)
          (fun e => by
            rw [e] at hc
            have e' : cntT (negL (b :: h')) = M + 1 := by
              have hc' : cntT (negL (b :: h')) + (M + 1) = (M + 1) + (M + 1) := by
                rw [hc]; exact Nat.two_mul _
              exact add_right_cancel hc'
            rw [ind_dec_true e, ind_dec_true e'])
          (fun ne => by
            rw [ind_dec_false ne, ind_dec_false (fun e => ne (by
              rw [e] at hc
              have hc' : (M + 1) + cntT (b :: h') = (M + 1) + (M + 1) := by
                rw [hc]; exact Nat.two_mul _
              exact add_left_cancel hc'))])
      rw [hcnt]
      show ind (!decide ((!b) = true)) * _ = ind (decide (b = true)) * _
      cases b <;> rfl
  rw [e1, e2, Nat.two_mul]

theorem E1_odd (k : Nat) (M : Nat) (hM : 2 ^ k = M + 1) : V2 (E1 (M + 1)) 0 := by
  have h := kummer_pow2 k
  rw [hM, ← E1_double] at h
  exact V2_of_double h

theorem D_eq_count (n m : Nat) :
    D m n = lsum ((words (cols n) (2 * m)).filter (Pm n m)) (fun _ => 1) := by
  rw [lsum_filter]
  exact lsum_congr _ (fun A _ => (Nat.mul_one _).symm)

theorem D_pow2_odd (k n : Nat) : V2 (D (2 ^ k) n) 0 := by
  have ⟨M, hM⟩ : ∃ M, 2 ^ k = M + 1 := by
    have h := pow2_pos k
    cases hc : 2 ^ k with
    | zero => rw [hc] at h; exact absurd h (Nat.not_succ_le_zero 0)
    | succ M => exact ⟨M, rfl⟩
  rw [hM, D_eq_count]
  let W := words (cols n) (2 * (M + 1))
  have hW := nodup_words (nodup_cols n) (2 * (M + 1))
  have hS : ∀ A, A ∈ W.filter (Pm n (M + 1)) → A ∈ W ∧ Pm n (M + 1) A = true :=
    fun A hA => mem_filter_iff.1 hA
  have ⟨C, hC⟩ := inv_parity (fun A => A.map (iota n)) (fun _ => 1) (W.filter (Pm n (M + 1)))
    (nodup_filter _ hW)
    (fun A hA => by
      have h := hS A hA
      refine mem_filter_iff.2 ⟨mem_words.2 ⟨by rw [length_map]; exact length_of_words h.1, fun c hc => ?_⟩,
        Pm_iota n (M + 1) A h.1 h.2⟩
      have ⟨c', hc', e⟩ := mem_map_iff.1 hc
      rw [← e]; exact iota_cols (letter_of_words h.1 c' hc'))
    (fun A hA => by
      have h := hS A hA
      rw [map_map']
      exact map_id_of A (fun c hc => iota_iota (colsLen_of_words h.1 c hc)))
    (fun _ _ => rfl)
  rw [hC]
  have hfix : lsum ((W.filter (Pm n (M + 1))).filter (fun A => decide (A.map (iota n) = A))) (fun _ => 1)
      = E n (M + 1) := by
    rw [lsum_filter, lsum_filter]
    rw [lsum_congr W (g := fun A => ind (decide (A.map (iota n) = A)) * ind (Pm n (M + 1) A)) (fun A _ => by
      nring [ind (Pm n (M + 1) A), ind (decide (A.map (iota n) = A))])]
    rw [fix_sum n (2 * (M + 1)) (fun A => ind (Pm n (M + 1) A))]
    unfold E
    exact lsum_congr _ (fun z hz => by rw [Pm_dbl n M z hz])
  rw [hfix, E_pow]
  exact V2_add_high (k := 1) (V2_pow_odd (E1_odd k M hM) n) (Nat.succ_pos 0) C

theorem thm1 (k n : Nat) : V2 (B (2 ^ k) n) (s2 n) := by
  have ⟨M, hM⟩ : ∃ M, 2 ^ k = M + 1 := by
    have h := pow2_pos k
    cases hc : 2 ^ k with
    | zero => rw [hc] at h; exact absurd h (Nat.not_succ_le_zero 0)
    | succ M => exact ⟨M, rfl⟩
  have h := D_pow2_odd k n
  rw [hM] at h ⊢
  rw [B_norm]
  exact V2_mul (kummer n) h

end BalancedGrid
