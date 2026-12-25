import BalancedGrid.Core

/-!
# BalancedGrid.Bridge: Combinatorial bridge `B m n = choose (2 * m) m * ct (A^m)` (`B_ct`) and symmetry divisibility (`ct_Ab_dv`) (axiom-free).
-/

namespace BalancedGrid.SmallGap
open BalancedGrid.Base BalancedGrid

def W (N j : Nat) : List (List Bool) := (allBits N).filter (fun c => decide (cntT c = j))

theorem mem_W {N j : Nat} {c : List Bool} : c ∈ W N j ↔ c.length = N ∧ cntT c = j := by
  constructor
  · intro h
    have h2 := mem_filter_iff.1 h
    exact ⟨length_of_words h2.1, of_decide_eq_true h2.2⟩
  · intro ⟨h1, h2⟩
    exact mem_filter_iff.2 ⟨mem_allBits h1, decide_eq_true h2⟩

theorem nodup_W (N j : Nat) : (W N j).Nodup := nodup_filter _ (nodup_words nodup_bits _)

theorem length_W (N j : Nat) : (W N j).length = choose N j := by
  unfold W
  rw [length_filter_eq]
  exact count_bits N j

theorem arr_W {N j : Nat} (r : List Bool) (hr : r.length = N) (f : List Bool → Nat) :
    lsum (W N j) (fun w => f (arr r w)) = lsum (W N j) f :=
  lsum_inj_self (arr r) f (W N j) (nodup_W N j)
    (fun c hc => by
      have h := mem_W.1 hc
      exact mem_W.2 ⟨by rw [length_arr r c (by rw [h.1, hr]), h.1], by rw [cntT_arr' r c (by rw [h.1, hr]), h.2]⟩)
    (fun c hc c' hc' e => arr_inj r c c' (by rw [(mem_W.1 hc).1, hr]) (by rw [(mem_W.1 hc').1, hr]) e)

def Ep (N j : Nat) : List V := (W N j).map (fun w => (bv w, rep N 0))

theorem ls_Ep (N j : Nat) (f : V → Nat) : lsum (Ep N j) f = lsum (W N j) (fun w => f (bv w, rep N 0)) :=
  lsum_map _ f _

theorem sy_Ep (N j : Nat) : Sy N (Ep N j) := by
  refine ⟨fun x hx => ?_, fun r hr f => ?_⟩
  · have ⟨w, hw, e⟩ := mem_map_iff.1 hx
    rw [← e]
    exact ⟨by show (bv w).length = N; rw [length_bv, (mem_W.1 hw).1], length_rep 0 N⟩
  · rw [ls_Ep, ls_Ep, ← arr_W r hr (fun w => f (bv w, rep N 0))]
    refine lsum_congr _ (fun w _ => ?_)
    show f (arr r (bv w), arr r (rep N 0)) = _
    have e := arr_rep 0 r
    rw [hr] at e
    rw [e, arr_bv]

theorem bd_Ab (N j : Nat) : Bd 1 (Ab (Ep N j)) := fun x hx => by
  have ⟨p, hp, h⟩ := mem_bindL.1 hx
  have ⟨q, hq, e⟩ := mem_map_iff.1 h
  have ⟨w, _, e1⟩ := mem_map_iff.1 hp
  have ⟨q', hq', e2⟩ := mem_map_iff.1 hq
  have ⟨w', _, e3⟩ := mem_map_iff.1 hq'
  rw [← e, ← e1, ← e2, ← e3]
  exact ⟨vadd_le (bv w) (rep N 0) 1 0 (bv_le_one w) (fun y hy => by rw [mem_rep hy]; exact Nat.le_refl 0),
    vadd_le (rep N 0) (bv w') 0 1 (fun y hy => by rw [mem_rep hy]; exact Nat.le_refl 0) (bv_le_one w')⟩

theorem ct_Ep_dv (N j : Nat) (X : List V) (hX : Sy N X) : Dv (choose N j) (ct (mulP (Ep N j) X)) := by
  refine ⟨lsum X (fun x => bal (pad (bv (rep j true ++ rep (N - j) false), rep N 0) x)), ?_⟩
  rw [ct_mul, ls_Ep, lsum_congr (W N j)
    (g := fun _ => lsum X (fun x => bal (pad (bv (rep j true ++ rep (N - j) false), rep N 0) x))) (fun w hw => ?_),
    lsum_const, length_W]
  have h := mem_W.1 hw
  have hN : cntN w = N - j := by
    have h1 := cnt_TN w
    rw [h.1, h.2] at h1
    have h3 : j ≤ N := by rw [← h1]; exact Nat.le_add_right j (cntN w)
    exact BalancedGrid.Base.add_right_cancel (c := j) (by rw [BalancedGrid.Base.sub_add_cancel h3, Nat.add_comm]; exact h1)
  have hw0 : arr w w = rep j true ++ rep (N - j) false := by rw [arr_self, h.2, hN]
  have e0 := arr_rep 0 w
  rw [h.1] at e0
  have hl : (bv w, rep N 0).1.length = N ∧ (bv w, rep N 0).2.length = N :=
    ⟨by show (bv w).length = N; rw [length_bv, h.1], length_rep 0 N⟩
  rw [← hX.2 w h.1 (fun x => bal (pad (bv (rep j true ++ rep (N - j) false), rep N 0) x))]
  refine lsum_congr X (fun x hx => ?_)
  have hx' := hX.1 x hx
  have e1 : arrV w (bv w, rep N 0) = (bv (rep j true ++ rep (N - j) false), rep N 0) := by
    show (arr w (bv w), arr w (rep N 0)) = _
    rw [arr_bv, hw0, e0]
  rw [← e1, ← arrV_pad w h.1 hl hx']
  exact (bal_arr w h.1 (x := pad (bv w, rep N 0) x)
    ⟨by show (vadd (bv w) x.1).length = N; rw [length_vadd _ _ (by rw [length_bv, h.1, hx'.1]), length_bv, h.1],
     by show (vadd (rep N 0) x.2).length = N; rw [length_vadd _ _ (by rw [length_rep, hx'.2]), length_rep]⟩).symm

theorem ct_Ab_dv (N j : Nat) (X : List V) (hX : Sy N X) : Dv (choose N j) (ct (mulP (Ab (Ep N j)) X)) := by
  have h := ct_Ep_dv N j _ (sy_mul (sy_bar (sy_Ep N j)) hX)
  rw [← ct_congr (mul_assoc' (Ep N j) (barP (Ep N j)) X)] at h
  exact h

theorem bv_inj : ∀ (c d : List Bool), bv c = bv d → c = d
  | [], [], _ => rfl
  | [], _ :: _, h => by cases (congrArg List.length h : 0 = _ + 1)
  | _ :: _, [], h => by cases (congrArg List.length h : _ + 1 = 0)
  | b :: c, b' :: d, h => by
    have h2 := cons_inj' (show ind b :: bv c = ind b' :: bv d from h)
    rw [bv_inj c d h2.2]
    cases b <;> cases b' <;> first
      | rfl
      | exact Nat.noConfusion h2.1

theorem bal_pair {N : Nat} (u v : List Nat) (hu : u.length = N) (hv : v.length = N) :
    bal (pad (u, rep N 0) (rep N 0, v)) = ind (decide (u = v)) := by
  show ind (decide (vadd u (rep N 0) = vadd (rep N 0) v)) = _
  have e1 := vadd_zero u
  have e2 := vadd_zero v
  rw [hu] at e1; rw [hv] at e2
  rw [vadd_comm u (rep N 0), e1, e2]

theorem ct_Ab (N j : Nat) : ct (Ab (Ep N j)) = choose N j := by
  show ct (mulP (Ep N j) (barP (Ep N j))) = _
  rw [ct_mul, ls_Ep, lsum_congr (W N j) (g := fun _ => 1) (fun w hw => ?_), lsum_const, length_W, Nat.mul_one]
  rw [ls_bar, ls_Ep]
  have h := mem_W.1 hw
  rw [lsum_congr (W N j) (g := fun w' => ind (decide (w' = w)) * 1) (fun w' hw' => ?_),
    lsum_point (fun _ => 1) w (W N j) (nodup_W N j) hw]
  have h' := mem_W.1 hw'
  show bal (pad (bv w, rep N 0) (rep N 0, bv w')) = _
  rw [bal_pair _ _ (by rw [length_bv, h.1]) (by rw [length_bv, h'.1]), Nat.mul_one]
  exact Decidable.byCases (p := w' = w)
    (fun e => by rw [ind_dec_true e, ind_dec_true (by rw [e])])
    (fun ne => by rw [ind_dec_false ne, ind_dec_false (fun e => ne (bv_inj _ _ e).symm)])

def vs (N j : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f (rep N 0)
  | k + 1, f => lsum (W N j) (fun w => vs N j k (fun u => f (vadd (bv w) u)))

theorem vs_congr {N j : Nat} : ∀ (k : Nat) {f g : List Nat → Nat}, (∀ u, u.length = N → f u = g u) →
    vs N j k f = vs N j k g
  | 0, _, _, h => h _ (length_rep 0 N)
  | k + 1, _, _, h => lsum_congr _ (fun w hw => vs_congr k (fun u hu => h _ (by
      rw [length_vadd _ _ (by rw [length_bv, (mem_W.1 hw).1, hu]), length_bv, (mem_W.1 hw).1])))

theorem vs_lsum {α : Type} (N j : Nat) (l : List α) : ∀ (k : Nat) (F : α → List Nat → Nat),
    lsum l (fun a => vs N j k (F a)) = vs N j k (fun u => lsum l (fun a => F a u))
  | 0, _ => rfl
  | k + 1, F => by
    show lsum l (fun a => lsum (W N j) (fun w => vs N j k (fun u => F a (vadd (bv w) u)))) = _
    rw [lsum_swap]
    exact lsum_congr _ (fun w _ => vs_lsum N j l k (fun a u => F a (vadd (bv w) u)))

theorem cols_split (n' : Nat) (f : List Bool → Nat) :
    lsum (cols (n' + 1)) f = lsum (W (2 * n' + 1) n') (fun c => f (true :: c))
      + lsum (W (2 * n' + 1) (n' + 1)) (fun c => f (false :: c)) := by
  have hL : 2 * (n' + 1) = 2 * n' + 1 + 1 := rfl
  unfold cols W allBits
  rw [hL, lsum_filter, lsum_words_succ, lsum_filter, lsum_filter]
  show lsum (words [false, true] (2 * n' + 1)) (fun w => ind (decide (0 + cntT w = n' + 1)) * f (false :: w))
    + (lsum (words [false, true] (2 * n' + 1)) (fun w => ind (decide (1 + cntT w = n' + 1)) * f (true :: w)) + 0) = _
  rw [Nat.add_zero, Nat.add_comm]
  refine congr (congrArg _ (lsum_congr _ (fun w _ => ?_))) (lsum_congr _ (fun w _ => ?_))
  · rw [Nat.add_comm 1 (cntT w)]
    exact Decidable.byCases (p := cntT w = n')
      (fun e => by rw [ind_dec_true e, ind_dec_true (by rw [e])])
      (fun ne => by rw [ind_dec_false ne, ind_dec_false (fun e => ne (Nat.succ.inj e))])
  · rw [Nat.zero_add]

theorem first_row (n' : Nat) : ∀ (L a b : Nat) (f : List Nat → Nat), a + b = L →
    lsum (words (cols (n' + 1)) L) (fun A =>
      ind (decide (nth (kap (2 * n' + 1 + 1) A) 0 = a)) * f ((kap (2 * n' + 1 + 1) A).tail))
    = choose L a * vs (2 * n' + 1) n' a (fun u => vs (2 * n' + 1) (n' + 1) b (fun v => f (vadd u v)))
  | 0, a, b, f, h => by
    have ha : a = 0 := Nat.le_antisymm (by rw [← h]; exact Nat.le_add_right a b) (Nat.zero_le a)
    have hb : b = 0 := Nat.le_antisymm (by rw [← h]; exact Nat.le_add_left b a) (Nat.zero_le b)
    rw [ha, hb]
    have h1 : ind (decide (nth (kap (2 * n' + 1 + 1) []) 0 = 0)) = 1 := ind_dec_true rfl
    show ind (decide (nth (kap (2 * n' + 1 + 1) []) 0 = 0)) * f (rep (2 * n' + 1) 0) + 0
      = 1 * f (vadd (rep (2 * n' + 1) 0) (rep (2 * n' + 1) 0))
    rw [h1, vadd_rep]; rfl
  | L + 1, a, b, f, h => by
    have hT : ∀ c : List Bool, lsum (words (cols (n' + 1)) L) (fun w =>
        ind (decide (nth (kap (2 * n' + 1 + 1) ((true :: c) :: w)) 0 = a)) * f ((kap (2 * n' + 1 + 1) ((true :: c) :: w)).tail))
        = lsum (words (cols (n' + 1)) L) (fun w =>
          ind (decide (nth (kap (2 * n' + 1 + 1) w) 0 + 1 = a)) * f (vadd (bv c) ((kap (2 * n' + 1 + 1) w).tail))) := by
      intro c
      refine lsum_congr _ (fun w hw => ?_)
      have hl := length_kap (2 * n' + 1 + 1) w (colsLen_of_words (n := n' + 1) hw)
      show ind (decide (nth (vadd (1 :: bv c) (kap (2 * n' + 1 + 1) w)) 0 = a))
        * f ((vadd (1 :: bv c) (kap (2 * n' + 1 + 1) w)).tail) = _
      generalize kap (2 * n' + 1 + 1) w = K at hl
      cases K with
      | nil => exact Nat.noConfusion hl
      | cons x K => show ind (decide (1 + x = a)) * f (vadd (bv c) K) = ind (decide (x + 1 = a)) * f (vadd (bv c) K)
                    rw [Nat.add_comm 1 x]
    have hF : ∀ c : List Bool, lsum (words (cols (n' + 1)) L) (fun w =>
        ind (decide (nth (kap (2 * n' + 1 + 1) ((false :: c) :: w)) 0 = a)) * f ((kap (2 * n' + 1 + 1) ((false :: c) :: w)).tail))
        = lsum (words (cols (n' + 1)) L) (fun w =>
          ind (decide (nth (kap (2 * n' + 1 + 1) w) 0 = a)) * f (vadd (bv c) ((kap (2 * n' + 1 + 1) w).tail))) := by
      intro c
      refine lsum_congr _ (fun w hw => ?_)
      have hl := length_kap (2 * n' + 1 + 1) w (colsLen_of_words (n := n' + 1) hw)
      show ind (decide (nth (vadd (0 :: bv c) (kap (2 * n' + 1 + 1) w)) 0 = a))
        * f ((vadd (0 :: bv c) (kap (2 * n' + 1 + 1) w)).tail) = _
      generalize kap (2 * n' + 1 + 1) w = K at hl
      cases K with
      | nil => exact Nat.noConfusion hl
      | cons x K => show ind (decide (0 + x = a)) * f (vadd (bv c) K) = ind (decide (x = a)) * f (vadd (bv c) K)
                    rw [Nat.zero_add]
    rw [lsum_words_succ, cols_split, lsum_congr _ (fun c _ => hT c), lsum_congr _ (fun c _ => hF c)]

    have eT : ∀ a', a = a' + 1 → lsum (W (2 * n' + 1) n') (fun c => lsum (words (cols (n' + 1)) L) (fun w =>
          ind (decide (nth (kap (2 * n' + 1 + 1) w) 0 + 1 = a)) * f (vadd (bv c) ((kap (2 * n' + 1 + 1) w).tail))))
        = choose L a' * vs (2 * n' + 1) n' a (fun u => vs (2 * n' + 1) (n' + 1) b (fun v => f (vadd u v))) := by
      intro a' ha
      have hab : a' + b = L := Nat.succ.inj ((Nat.succ_add a' b).symm.trans (show a' + 1 + b = L + 1 by rw [← ha]; exact h))
      rw [ha]
      show _ = choose L a' * lsum (W (2 * n' + 1) n') (fun w => vs (2 * n' + 1) n' a' (fun u =>
        vs (2 * n' + 1) (n' + 1) b (fun v => f (vadd (vadd (bv w) u) v))))
      rw [← lsum_mul]
      refine lsum_congr _ (fun c _ => ?_)
      rw [vs_congr a' (g := fun u => vs (2 * n' + 1) (n' + 1) b (fun v => f (vadd (bv c) (vadd u v))))
        (fun u _ => vs_congr b (fun v _ => by rw [vadd_assoc])),
        ← first_row n' L a' b (fun u => f (vadd (bv c) u)) hab]
      refine lsum_congr _ (fun w _ => ?_)
      exact Decidable.byCases (p := nth (kap (2 * n' + 1 + 1) w) 0 = a')
        (fun e => by rw [ind_dec_true e, ind_dec_true (by rw [e])])
        (fun ne => by rw [ind_dec_false ne, ind_dec_false (fun e => ne (Nat.succ.inj e))])

    have eF : ∀ b', b = b' + 1 → lsum (W (2 * n' + 1) (n' + 1)) (fun c => lsum (words (cols (n' + 1)) L) (fun w =>
          ind (decide (nth (kap (2 * n' + 1 + 1) w) 0 = a)) * f (vadd (bv c) ((kap (2 * n' + 1 + 1) w).tail))))
        = choose L a * vs (2 * n' + 1) n' a (fun u => vs (2 * n' + 1) (n' + 1) b (fun v => f (vadd u v))) := by
      intro b' hb
      have hab : a + b' = L := Nat.succ.inj (show a + (b' + 1) = L + 1 by rw [← hb]; exact h)
      rw [hb]
      show _ = choose L a * vs (2 * n' + 1) n' a (fun u => lsum (W (2 * n' + 1) (n' + 1)) (fun w =>
        vs (2 * n' + 1) (n' + 1) b' (fun v => f (vadd u (vadd (bv w) v)))))
      rw [← vs_lsum, ← lsum_mul]
      refine lsum_congr _ (fun c _ => ?_)
      rw [first_row n' L a b' (fun u => f (vadd (bv c) u)) hab]
      refine congrArg _ (vs_congr a (fun u _ => vs_congr b' (fun v _ => ?_)))
      rw [← vadd_assoc, ← vadd_assoc, vadd_comm (bv c) u]
    cases a with
    | zero =>
      rw [lsum_zero (W (2 * n' + 1) n') (fun c _ => lsum_zero _ (fun w _ => by
        rw [ind_dec_false (fun e => Nat.noConfusion e), Nat.zero_mul])), Nat.zero_add]
      have hb : b = L + 1 := by rw [← h, Nat.zero_add]
      rw [eF L hb, choose_zero, choose_zero]
    | succ a' =>
      cases b with
      | zero =>
        rw [eT a' rfl]
        have hL : a' = L := Nat.succ.inj h
        rw [lsum_zero (W (2 * n' + 1) (n' + 1)) (fun c _ => by
          have h3 := first_row_big n' L (a' + 1) (fun u => f (vadd (bv c) u)) (by rw [hL]; exact Nat.lt_succ_self L)
          exact h3), Nat.add_zero, hL, choose_self, choose_self]
      | succ b' =>
        rw [eT a' rfl, eF b' rfl, choose_succ, BalancedGrid.Base.add_mul]
where

  first_row_big (n' L a : Nat) (g : List Nat → Nat) (h : L < a) :
      lsum (words (cols (n' + 1)) L) (fun w =>
        ind (decide (nth (kap (2 * n' + 1 + 1) w) 0 = a)) * g ((kap (2 * n' + 1 + 1) w).tail)) = 0 := by
    refine lsum_zero _ (fun w hw => ?_)
    have hl := length_kap (2 * n' + 1 + 1) w (colsLen_of_words (n := n' + 1) hw)
    have hle := kap_le (2 * n' + 1 + 1) w
    rw [length_of_words hw] at hle
    rw [ind_dec_false (fun e => ?_), Nat.zero_mul]
    generalize kap (2 * n' + 1 + 1) w = K at hl hle e
    cases K with
    | nil => exact Nat.noConfusion hl
    | cons x K =>
      have hx : x = a := e
      have h1 := hle x (List.Mem.head _)
      rw [hx] at h1
      exact absurd (Nat.lt_of_lt_of_le h h1) (Nat.lt_irrefl L)

theorem negL_W (n' : Nat) (f : List Bool → Nat) :
    lsum (W (2 * n' + 1) (n' + 1)) f = lsum (W (2 * n' + 1) n') (fun w => f (negL w)) := by
  rw [← lsum_map negL f]
  refine lsum_perm f _ _ (nodup_W _ _) (nodup_map (fun x _ y _ (e : negL x = negL y) => by
    have h := congrArg negL e
    rw [negL_negL x, negL_negL y] at h; exact h) (nodup_W _ _)) (fun c => ⟨fun h => ?_, fun h => ?_⟩)
  · have h1 := mem_W.1 h
    refine mem_map_iff.2 ⟨negL c, mem_W.2 ⟨by rw [length_negL, h1.1], ?_⟩, negL_negL c⟩
    have h2 := cntT_negL c
    rw [h1.1, h1.2] at h2
    exact BalancedGrid.Base.add_right_cancel (c := n' + 1) (by rw [h2]; nring [n'])
  · have ⟨w, hw, e⟩ := mem_map_iff.1 h
    have h1 := mem_W.1 hw
    rw [← e]
    refine mem_W.2 ⟨by rw [length_negL, h1.1], ?_⟩
    have h2 := cntT_negL w
    rw [h1.1, h1.2] at h2
    exact BalancedGrid.Base.add_right_cancel (c := n') (by rw [h2]; nring [n'])

theorem vs_neg (n' : Nat) : ∀ (b : Nat) (g h : List Nat → Nat),
    (∀ v v' : List Nat, v.length = 2 * n' + 1 → v'.length = 2 * n' + 1 → vadd v' v = rep (2 * n' + 1) b → g v = h v') →
    vs (2 * n' + 1) (n' + 1) b g = vs (2 * n' + 1) n' b h
  | 0, g, h, H => H _ _ (length_rep 0 _) (length_rep 0 _) (vadd_rep 0 0 _)
  | b + 1, g, h, H => by
    show lsum (W (2 * n' + 1) (n' + 1)) (fun w => vs (2 * n' + 1) (n' + 1) b (fun u => g (vadd (bv w) u)))
      = lsum (W (2 * n' + 1) n') (fun w => vs (2 * n' + 1) n' b (fun u => h (vadd (bv w) u)))
    rw [negL_W]
    refine lsum_congr _ (fun w hw => vs_neg n' b _ _ (fun v v' hv hv' e => ?_))
    have h1 := (mem_W.1 hw).1
    refine H _ _ ?_ ?_ ?_
    · rw [length_vadd _ _ (by rw [length_bv, length_negL, h1, hv]), length_bv, length_negL, h1]
    · rw [length_vadd _ _ (by rw [length_bv, h1, hv']), length_bv, h1]
    · have e1 := bv_negL w
      rw [h1] at e1
      rw [vadd_assoc, ← vadd_assoc v' (bv (negL w)) v, vadd_comm v' (bv (negL w)), vadd_assoc, ← vadd_assoc,
        vadd_comm (bv w), e1, e, vadd_rep, Nat.add_comm 1 b]

theorem vadd_right_cancel : ∀ (N : Nat) (u v w : List Nat), u.length = N → v.length = N → w.length = N →
    vadd u w = vadd v w → u = v
  | 0, [], [], _, _, _, _, _ => rfl
  | 0, _ :: _, _, _, h, _, _, _ => Nat.noConfusion h
  | 0, _, _ :: _, _, _, h, _, _ => Nat.noConfusion h
  | _ + 1, [], _, _, h, _, _, _ => Nat.noConfusion h
  | _ + 1, _, [], _, _, h, _, _ => Nat.noConfusion h
  | _ + 1, _, _, [], _, _, h, _ => Nat.noConfusion h
  | N + 1, a :: u, b :: v, c :: w, hu, hv, hw, h => by
    have h2 := cons_inj' (show (a + c) :: vadd u w = (b + c) :: vadd v w from h)
    rw [BalancedGrid.Base.add_right_cancel h2.1,
      vadd_right_cancel N u v w (Nat.succ.inj hu) (Nat.succ.inj hv) (Nat.succ.inj hw) h2.2]

theorem ls_pw_Ab (N j : Nat) : ∀ (k : Nat) (f : V → Nat),
    lsum (pw N (Ab (Ep N j)) k) f = vs N j k (fun u => vs N j k (fun v => f (u, v)))
  | 0, f => Nat.add_zero _
  | k + 1, f => by
    show lsum (mulP (mulP (Ep N j) (barP (Ep N j))) (pw N (Ab (Ep N j)) k)) f
      = lsum (W N j) (fun w => vs N j k (fun u => lsum (W N j) (fun w' => vs N j k (fun v => f (vadd (bv w) u, vadd (bv w') v)))))
    rw [ls_mul, ls_mul, ls_Ep]
    refine lsum_congr _ (fun w hw => ?_)
    rw [← vs_lsum, ls_bar, ls_Ep]
    refine lsum_congr _ (fun w' hw' => ?_)
    rw [ls_pw_Ab N j k]
    refine vs_congr k (fun u _ => vs_congr k (fun v _ => ?_))
    show f (vadd (vadd (bv w) (rep N 0)) u, vadd (vadd (rep N 0) (bv w')) v) = _
    have e1 := vadd_zero (bv w)
    have e2 := vadd_zero (bv w')
    rw [length_bv, (mem_W.1 hw).1] at e1
    rw [length_bv, (mem_W.1 hw').1] at e2
    rw [vadd_comm (bv w) (rep N 0), e1, e2]

theorem B_ct (m n' : Nat) :
    B m (n' + 1) = choose (2 * m) m * ct (pw (2 * n' + 1) (Ab (Ep (2 * n' + 1) n')) m) := by
  have h2 : 2 * (n' + 1) = 2 * n' + 1 + 1 := rfl
  rw [B_eq_lsum, h2]
  have hf := first_row n' (2 * m) m m (fun u => ind (decide (u = rep (2 * n' + 1) m))) (Nat.two_mul m).symm
  have e1 : lsum (words (cols (n' + 1)) (2 * m)) (fun A => ind (decide (kap (2 * n' + 1 + 1) A = rep (2 * n' + 1 + 1) m)))
      = lsum (words (cols (n' + 1)) (2 * m)) (fun A =>
        ind (decide (nth (kap (2 * n' + 1 + 1) A) 0 = m)) * ind (decide ((kap (2 * n' + 1 + 1) A).tail = rep (2 * n' + 1) m))) := by
    refine lsum_congr _ (fun A hA => ?_)
    have hl := length_kap (2 * n' + 1 + 1) A (colsLen_of_words (n := n' + 1) hA)
    generalize kap (2 * n' + 1 + 1) A = K at hl
    cases K with
    | nil => exact Nat.noConfusion hl
    | cons x K =>
      show ind (decide (x :: K = m :: rep (2 * n' + 1) m)) = ind (decide (x = m)) * ind (decide (K = rep (2 * n' + 1) m))
      exact Decidable.byCases (p := x = m)
        (fun ex => Decidable.byCases (p := K = rep (2 * n' + 1) m)
          (fun eK => by rw [ind_dec_true ex, ind_dec_true eK, ind_dec_true (by rw [ex, eK])])
          (fun nK => by rw [ind_dec_false nK, ind_dec_false (fun e => nK (cons_inj' e).2)]; rfl))
        (fun nx => by rw [ind_dec_false nx, ind_dec_false (fun e => nx (cons_inj' e).1), Nat.zero_mul])
  rw [e1, hf]
  refine congrArg _ ?_
  show _ = lsum (pw (2 * n' + 1) (Ab (Ep (2 * n' + 1) n')) m) bal
  rw [ls_pw_Ab]
  refine vs_congr m (fun u hu => vs_neg n' m _ _ (fun v v' hv hv' e => ?_))
  show ind (decide (vadd u v = rep (2 * n' + 1) m)) = ind (decide (u = v'))
  exact Decidable.byCases (p := u = v')
    (fun e2 => by rw [ind_dec_true e2, ind_dec_true (by rw [e2, e])])
    (fun ne => by rw [ind_dec_false ne, ind_dec_false (fun e2 => ne
      (vadd_right_cancel _ u v' v hu hv' hv (e2.trans e.symm)))])

theorem choose_half (n' : Nat) : choose (2 * (n' + 1)) (n' + 1) = 2 * choose (2 * n' + 1) n' := by
  have h : choose (2 * n' + 1) (n' + 1) = choose (2 * n' + 1) n' := by
    rw [← length_W, ← length_W]
    have e := negL_W n' (fun _ => 1)
    rw [lsum_const, lsum_const, Nat.mul_one, Nat.mul_one] at e
    exact e
  show choose (2 * n' + 1) n' + choose (2 * n' + 1) (n' + 1) = _
  rw [h]
  exact (Nat.two_mul _).symm

theorem V2_half (n' t : Nat) (h : s2 (n' + 1) = t + 1) : V2 (choose (2 * n' + 1) n') t := by
  have hk := kummer (n' + 1)
  rw [choose_half, h, Nat.add_comm t 1] at hk
  exact V2_cancel hk (V2_pow2 1)

end BalancedGrid.SmallGap
