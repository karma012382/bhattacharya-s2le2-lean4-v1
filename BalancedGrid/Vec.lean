import BalancedGrid.Val

/-!
# BalancedGrid.Vec: Column-word row-sum vectors (`kap`), vector arithmetic, and forced-vector identities (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

variable {α : Type}

def cntT : List Bool → Nat
  | [] => 0
  | b :: l => ind b + cntT l

theorem cntT_append : ∀ (x y : List Bool), cntT (x ++ y) = cntT x + cntT y
  | [], _ => (Nat.zero_add _).symm
  | b :: x, y => by show ind b + cntT (x ++ y) = (ind b + cntT x) + cntT y; rw [cntT_append x y, Nat.add_assoc]

theorem cntT_le : ∀ (x : List Bool), cntT x ≤ x.length
  | [] => Nat.le_refl 0
  | b :: x => by
    show ind b + cntT x ≤ x.length + 1
    have h1 := ind_le_one b
    have h2 := cntT_le x
    lin [ind b, cntT x, x.length] using h1, h2

def negL : List Bool → List Bool
  | [] => []
  | b :: l => (!b) :: negL l

theorem length_negL : ∀ (x : List Bool), (negL x).length = x.length
  | [] => rfl
  | _ :: x => by show (negL x).length + 1 = x.length + 1; rw [length_negL x]

theorem negL_negL : ∀ (x : List Bool), negL (negL x) = x
  | [] => rfl
  | b :: x => by
    show (!(!b)) :: negL (negL x) = b :: x
    rw [negL_negL x]
    cases b <;> rfl

theorem negL_append : ∀ (x y : List Bool), negL (x ++ y) = negL x ++ negL y
  | [], _ => rfl
  | b :: x, y => by show (!b) :: negL (x ++ y) = (!b) :: (negL x ++ negL y); rw [negL_append x y]

theorem cntT_negL : ∀ (x : List Bool), cntT (negL x) + cntT x = x.length
  | [] => rfl
  | b :: x => by
    show (ind (!b) + cntT (negL x)) + (ind b + cntT x) = x.length + 1
    have h := cntT_negL x
    cases b
    · show (1 + cntT (negL x)) + (0 + cntT x) = x.length + 1
      rw [← h]; nring [cntT (negL x), cntT x]
    · show (0 + cntT (negL x)) + (1 + cntT x) = x.length + 1
      rw [← h]; nring [cntT (negL x), cntT x]

def bv (c : List Bool) : List Nat := c.map ind

def vadd : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | a :: u, b :: v => (a + b) :: vadd u v

def smul (s : Nat) (v : List Nat) : List Nat := v.map (fun a => s * a)

def kap (N : Nat) : List (List Bool) → List Nat
  | [] => rep N 0
  | c :: w => vadd (bv c) (kap N w)

theorem length_bv (c : List Bool) : (bv c).length = c.length := length_map _ _

theorem length_smul (s : Nat) (v : List Nat) : (smul s v).length = v.length := length_map _ _

theorem length_vadd : ∀ (u v : List Nat), u.length = v.length → (vadd u v).length = u.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: u, _ :: v, h => by
    show (vadd u v).length + 1 = u.length + 1
    rw [length_vadd u v (Nat.succ.inj h)]

theorem vadd_comm : ∀ (u v : List Nat), vadd u v = vadd v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    show (a + b) :: vadd u v = (b + a) :: vadd v u
    rw [vadd_comm u v, Nat.add_comm]

theorem vadd_assoc : ∀ (u v w : List Nat), vadd (vadd u v) w = vadd u (vadd v w)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: u, b :: v, c :: w => by
    show (a + b + c) :: vadd (vadd u v) w = (a + (b + c)) :: vadd u (vadd v w)
    rw [vadd_assoc u v w, Nat.add_assoc]

theorem vadd_rep (a b : Nat) : ∀ N : Nat, vadd (rep N a) (rep N b) = rep N (a + b)
  | 0 => rfl
  | N + 1 => by show (a + b) :: vadd (rep N a) (rep N b) = (a + b) :: rep N (a + b); rw [vadd_rep a b N]

theorem vadd_zero : ∀ (v : List Nat), vadd (rep v.length 0) v = v
  | [] => rfl
  | a :: v => by show (0 + a) :: vadd (rep v.length 0) v = a :: v; rw [vadd_zero v, Nat.zero_add]

theorem vadd_append : ∀ (a a' b b' : List Nat), a.length = a'.length →
    vadd (a ++ b) (a' ++ b') = vadd a a' ++ vadd b b'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | x :: a, y :: a', b, b', h => by
    show (x + y) :: vadd (a ++ b) (a' ++ b') = (x + y) :: (vadd a a' ++ vadd b b')
    rw [vadd_append a a' b b' (Nat.succ.inj h)]

theorem smul_vadd (s : Nat) : ∀ (u v : List Nat), smul s (vadd u v) = vadd (smul s u) (smul s v)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    show (s * (a + b)) :: smul s (vadd u v) = (s * a + s * b) :: vadd (smul s u) (smul s v)
    rw [smul_vadd s u v, Nat.mul_add]

theorem smul_double (s : Nat) : ∀ (u : List Nat), smul s (vadd u u) = smul (s * 2) u
  | [] => rfl
  | a :: u => by
    show (s * (a + a)) :: smul s (vadd u u) = (s * 2 * a) :: smul (s * 2) u
    rw [smul_double s u]
    have e : s * (a + a) = s * 2 * a := by nring [s, a]
    rw [e]

theorem smul_one : ∀ (u : List Nat), smul 1 u = u
  | [] => rfl
  | a :: u => by show (1 * a) :: smul 1 u = a :: u; rw [smul_one u, Nat.one_mul]

theorem smul_rep (s a : Nat) : ∀ N : Nat, smul s (rep N a) = rep N (s * a)
  | 0 => rfl
  | N + 1 => by show (s * a) :: smul s (rep N a) = (s * a) :: rep N (s * a); rw [smul_rep s a N]

def ColsLen (N : Nat) (w : List (List Bool)) : Prop := ∀ c, c ∈ w → c.length = N

theorem colsLen_tail {N : Nat} {c : List Bool} {w : List (List Bool)} (h : ColsLen N (c :: w)) :
    ColsLen N w := fun x hx => h x (List.Mem.tail _ hx)

theorem length_kap (N : Nat) : ∀ (w : List (List Bool)), ColsLen N w → (kap N w).length = N
  | [], _ => length_rep 0 N
  | c :: w, h => by
    show (vadd (bv c) (kap N w)).length = N
    rw [length_vadd _ _ (by rw [length_bv, length_kap N w (colsLen_tail h), h c (List.Mem.head _)]),
      length_bv, h c (List.Mem.head _)]

theorem kap_append (N : Nat) : ∀ (x y : List (List Bool)), ColsLen N y →
    kap N (x ++ y) = vadd (kap N x) (kap N y)
  | [], y, h => by
    show kap N y = vadd (rep N 0) (kap N y)
    have e := vadd_zero (kap N y)
    rw [length_kap N y h] at e
    exact e.symm
  | c :: x, y, h => by
    show vadd (bv c) (kap N (x ++ y)) = vadd (vadd (bv c) (kap N x)) (kap N y)
    rw [kap_append N x y h, vadd_assoc]

theorem colsLen_append {N : Nat} {x y : List (List Bool)} (hx : ColsLen N x) (hy : ColsLen N y) :
    ColsLen N (x ++ y) := fun c hc => by
  cases mem_append_iff.1 hc with
  | inl h => exact hx c h
  | inr h => exact hy c h

theorem kap_rot1 (N : Nat) : ∀ (w : List (List Bool)), ColsLen N w → kap N (rot1 w) = kap N w
  | [], _ => rfl
  | c :: w, h => by
    show kap N (w ++ [c]) = vadd (bv c) (kap N w)
    have hc : ColsLen N [c] := fun x hx => by
      cases hx with
      | head => exact h c (List.Mem.head _)
      | tail _ hx => exact absurd hx (fun h => not_mem_nil h)
    rw [kap_append N w [c] hc]
    show vadd (kap N w) (vadd (bv c) (rep N 0)) = _
    have e := vadd_zero (bv c)
    rw [length_bv, h c (List.Mem.head _)] at e
    rw [vadd_comm (bv c) (rep N 0), e, vadd_comm]

theorem kap_sq (N : Nat) (s : Nat) (z : List (List Bool)) (h : ColsLen N z) :
    smul s (kap N (z ++ z)) = smul (s * 2) (kap N z) := by
  rw [kap_append N z z h, smul_double]

theorem vadd_le : ∀ (u v : List Nat) (A B : Nat), (∀ y, y ∈ u → y ≤ A) → (∀ y, y ∈ v → y ≤ B) →
    ∀ y, y ∈ vadd u v → y ≤ A + B
  | [], _, _, _, _, _, _, h => absurd h (fun h => not_mem_nil h)
  | _ :: _, [], _, _, _, _, _, h => absurd h (fun h => not_mem_nil h)
  | a :: u, b :: v, A, B, hu, hv, y, h => by
    cases h with
    | head => exact Nat.add_le_add (hu a (List.Mem.head _)) (hv b (List.Mem.head _))
    | tail _ h =>
      exact vadd_le u v A B (fun y hy => hu y (List.Mem.tail _ hy)) (fun y hy => hv y (List.Mem.tail _ hy)) y h

theorem bv_le_one : ∀ (c : List Bool) (y : Nat), y ∈ bv c → y ≤ 1
  | [], _, h => absurd h (fun h => not_mem_nil h)
  | b :: c, y, h => by
    cases h with
    | head => exact ind_le_one b
    | tail _ h => exact bv_le_one c y h

theorem kap_le (N : Nat) : ∀ (w : List (List Bool)) (y : Nat), y ∈ kap N w → y ≤ w.length
  | [], y, h => by rw [mem_rep h]; exact Nat.le_refl 0
  | c :: w, y, h => by
    have h2 := vadd_le (bv c) (kap N w) 1 w.length (bv_le_one c) (kap_le N w) y h
    show y ≤ w.length + 1
    rw [Nat.add_comm]; exact h2

theorem force_scalar {y z P Q M : Nat} (h : y + P * z = P * Q + M) (hy : y ≤ 2 * M) (hM : M < P) :
    y = M ∧ z = Q := by
  cases Nat.lt_or_ge Q z with
  | inl hl =>
    have h1 := Nat.mul_le_mul_left P hl
    have h1' : P * Q + P ≤ P * z := h1
    exact absurd h (fun h => by lin [y, P, z, Q, M] using h1', hM, h)
  | inr hg =>
    cases Nat.eq_or_lt_of_le hg with
    | inl e =>
      rw [e] at h
      exact ⟨add_right_cancel (h.trans (Nat.add_comm _ _)), e⟩
    | inr hl =>
      have h2 := Nat.mul_le_mul_left P hl
      have h2' : P * z + P ≤ P * Q := h2
      exact absurd h (fun h => by lin [y, P, z, Q, M] using h.symm, h2', hM, hy)

theorem force_vec (P Q M : Nat) (hM : M < P) : ∀ (N : Nat) (u v : List Nat), u.length = N → v.length = N →
    (∀ y, y ∈ u → y ≤ 2 * M) → vadd u (smul P v) = rep N (P * Q + M) → u = rep N M ∧ v = rep N Q
  | 0, [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | 0, _ :: _, _, hu, _, _, _ => Nat.noConfusion hu
  | 0, [], _ :: _, _, hv, _, _ => Nat.noConfusion hv
  | _ + 1, [], _, hu, _, _, _ => Nat.noConfusion hu
  | _ + 1, _ :: _, [], _, hv, _, _ => Nat.noConfusion hv
  | N + 1, a :: u, b :: v, hu, hv, hb, h => by
    have h1 := cons_inj' h
    have hs := force_scalar h1.1 (hb a (List.Mem.head _)) hM
    have hr := force_vec P Q M hM N u v (Nat.succ.inj hu) (Nat.succ.inj hv)
      (fun y hy => hb y (List.Mem.tail _ hy)) h1.2
    rw [hs.1, hs.2, hr.1, hr.2]
    exact ⟨rfl, rfl⟩

theorem force_ind (P Q M : Nat) (hM : M < P) (N : Nat) (u v : List Nat) (hu : u.length = N)
    (hv : v.length = N) (hb : ∀ y, y ∈ u → y ≤ 2 * M) :
    ind (decide (vadd u (smul P v) = rep N (P * Q + M)))
      = ind (decide (u = rep N M)) * ind (decide (v = rep N Q)) := by
  exact Decidable.byCases (p := vadd u (smul P v) = rep N (P * Q + M))
    (fun h => by
      have hr := force_vec P Q M hM N u v hu hv hb h
      rw [ind_dec_true h, ind_dec_true hr.1, ind_dec_true hr.2])
    (fun h => by
      rw [ind_dec_false h]
      exact Decidable.byCases (p := u = rep N M)
        (fun e1 => Decidable.byCases (p := v = rep N Q)
          (fun e2 => by
            apply absurd _ h
            rw [e1, e2, smul_rep, vadd_rep, Nat.add_comm])
          (fun e2 => by rw [ind_dec_false e2, Nat.mul_zero]))
        (fun e1 => by rw [ind_dec_false e1, Nat.zero_mul]))

def sel : List Bool → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | b :: r, x :: l => cond b (x :: sel r l) (sel r l)

def rej : List Bool → List α → List α
  | [], _ => []
  | _ :: _, [] => []
  | b :: r, x :: l => cond b (rej r l) (x :: rej r l)

def arr (r : List Bool) (l : List α) : List α := sel r l ++ rej r l

theorem sel_map {β : Type} (f : α → β) : ∀ (r : List Bool) (l : List α), sel r (l.map f) = (sel r l).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: r, x :: l => by
    cases b
    · exact sel_map f r l
    · show f x :: sel r (l.map f) = f x :: (sel r l).map f
      rw [sel_map f r l]

theorem rej_map {β : Type} (f : α → β) : ∀ (r : List Bool) (l : List α), rej r (l.map f) = (rej r l).map f
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: r, x :: l => by
    cases b
    · show f x :: rej r (l.map f) = f x :: (rej r l).map f
      rw [rej_map f r l]
    · exact rej_map f r l

theorem map_append' {β : Type} (f : α → β) : ∀ (x y : List α), (x ++ y).map f = x.map f ++ y.map f
  | [], _ => rfl
  | a :: x, y => by show f a :: (x ++ y).map f = f a :: (x.map f ++ y.map f); rw [map_append' f x y]

theorem arr_bv (r c : List Bool) : arr r (bv c) = bv (arr r c) := by
  show sel r (c.map ind) ++ rej r (c.map ind) = (sel r c ++ rej r c).map ind
  rw [sel_map, rej_map, map_append']

theorem length_sel : ∀ (r : List Bool) (l : List α), l.length = r.length → (sel r l).length = cntT r
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | b :: r, x :: l, h => by
    have h' := Nat.succ.inj h
    cases b
    · show (sel r l).length = 0 + cntT r
      rw [length_sel r l h', Nat.zero_add]
    · show (sel r l).length + 1 = 1 + cntT r
      rw [length_sel r l h', Nat.add_comm]

theorem sel_vadd : ∀ (r : List Bool) (u v : List Nat), u.length = r.length → v.length = r.length →
    sel r (vadd u v) = vadd (sel r u) (sel r v)
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | b :: r, a :: u, c :: v, hu, hv => by
    cases b
    · exact sel_vadd r u v (Nat.succ.inj hu) (Nat.succ.inj hv)
    · show (a + c) :: sel r (vadd u v) = (a + c) :: vadd (sel r u) (sel r v)
      rw [sel_vadd r u v (Nat.succ.inj hu) (Nat.succ.inj hv)]

theorem rej_vadd : ∀ (r : List Bool) (u v : List Nat), u.length = r.length → v.length = r.length →
    rej r (vadd u v) = vadd (rej r u) (rej r v)
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | b :: r, a :: u, c :: v, hu, hv => by
    cases b
    · show (a + c) :: rej r (vadd u v) = (a + c) :: vadd (rej r u) (rej r v)
      rw [rej_vadd r u v (Nat.succ.inj hu) (Nat.succ.inj hv)]
    · exact rej_vadd r u v (Nat.succ.inj hu) (Nat.succ.inj hv)

theorem arr_vadd (r : List Bool) (u v : List Nat) (hu : u.length = r.length) (hv : v.length = r.length) :
    arr r (vadd u v) = vadd (arr r u) (arr r v) := by
  show sel r (vadd u v) ++ rej r (vadd u v) = vadd (sel r u ++ rej r u) (sel r v ++ rej r v)
  rw [sel_vadd r u v hu hv, rej_vadd r u v hu hv, vadd_append _ _ _ _ (by rw [length_sel r u hu, length_sel r v hv])]

theorem sel_rep (x : α) : ∀ (r : List Bool), sel r (rep r.length x) = rep (cntT r) x
  | [] => rfl
  | b :: r => by
    cases b
    · show sel r (rep r.length x) = rep (0 + cntT r) x
      rw [sel_rep x r, Nat.zero_add]
    · show x :: sel r (rep r.length x) = rep (1 + cntT r) x
      rw [sel_rep x r, Nat.add_comm]; rfl

def cntN : List Bool → Nat
  | [] => 0
  | b :: l => ind (!b) + cntN l

theorem cnt_TN : ∀ (r : List Bool), cntT r + cntN r = r.length
  | [] => rfl
  | b :: r => by
    show (ind b + cntT r) + (ind (!b) + cntN r) = r.length + 1
    rw [← cnt_TN r]
    cases b
    · show (0 + cntT r) + (1 + cntN r) = cntT r + cntN r + 1
      nring [cntT r, cntN r]
    · show (1 + cntT r) + (0 + cntN r) = cntT r + cntN r + 1
      nring [cntT r, cntN r]

theorem rej_rep (x : α) : ∀ (r : List Bool), rej r (rep r.length x) = rep (cntN r) x
  | [] => rfl
  | b :: r => by
    cases b
    · show x :: rej r (rep r.length x) = rep (1 + cntN r) x
      rw [rej_rep x r, Nat.add_comm]; rfl
    · show rej r (rep r.length x) = rep (0 + cntN r) x
      rw [rej_rep x r, Nat.zero_add]

theorem rep_add' (x : α) (a b : Nat) : rep (a + b) x = rep a x ++ rep b x := by
  rw [Nat.add_comm, rep_add]

theorem arr_rep (x : α) (r : List Bool) : arr r (rep r.length x) = rep r.length x := by
  show sel r (rep r.length x) ++ rej r (rep r.length x) = _
  rw [sel_rep, rej_rep, ← rep_add', cnt_TN]

theorem sel_self : ∀ (r : List Bool), sel r r = rep (cntT r) true
  | [] => rfl
  | b :: r => by
    cases b
    · show sel r r = rep (0 + cntT r) true
      rw [sel_self r, Nat.zero_add]
    · show true :: sel r r = rep (1 + cntT r) true
      rw [sel_self r, Nat.add_comm]; rfl

theorem rej_self : ∀ (r : List Bool), rej r r = rep (cntN r) false
  | [] => rfl
  | b :: r => by
    cases b
    · show false :: rej r r = rep (1 + cntN r) false
      rw [rej_self r, Nat.add_comm]; rfl
    · show rej r r = rep (0 + cntN r) false
      rw [rej_self r, Nat.zero_add]

theorem arr_self (r : List Bool) : arr r r = rep (cntT r) true ++ rep (cntN r) false := by
  show sel r r ++ rej r r = _
  rw [sel_self, rej_self]

theorem sel_rej_length : ∀ (r : List Bool) (l : List α), l.length = r.length →
    (sel r l).length + (rej r l).length = l.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | b :: r, x :: l, h => by
    have h2 := sel_rej_length r l (Nat.succ.inj h)
    cases b
    · show (sel r l).length + ((rej r l).length + 1) = l.length + 1
      rw [← h2, Nat.add_assoc]
    · show ((sel r l).length + 1) + (rej r l).length = l.length + 1
      rw [← h2, Nat.add_right_comm]

theorem length_arr (r : List Bool) (l : List α) (h : l.length = r.length) : (arr r l).length = l.length := by
  show (sel r l ++ rej r l).length = _
  rw [length_append, sel_rej_length r l h]

theorem cntT_arr : ∀ (r c : List Bool), c.length = r.length → cntT (sel r c) + cntT (rej r c) = cntT c
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | b :: r, x :: c, h => by
    have h2 := cntT_arr r c (Nat.succ.inj h)
    cases b
    · show cntT (sel r c) + (ind x + cntT (rej r c)) = ind x + cntT c
      rw [← h2]; nring [cntT (sel r c), cntT (rej r c), ind x]
    · show (ind x + cntT (sel r c)) + cntT (rej r c) = ind x + cntT c
      rw [← h2, Nat.add_assoc]

theorem cntT_arr' (r c : List Bool) (h : c.length = r.length) : cntT (arr r c) = cntT c := by
  show cntT (sel r c ++ rej r c) = _
  rw [cntT_append, cntT_arr r c h]

theorem sel_rej_inj : ∀ (r : List Bool) (l l' : List α), l.length = r.length → l'.length = r.length →
    sel r l = sel r l' → rej r l = rej r l' → l = l'
  | [], [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _, _ => Nat.noConfusion h
  | [], [], _ :: _, _, h, _, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _, _, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h, _, _ => Nat.noConfusion h
  | b :: r, x :: l, x' :: l', h, h', hs, hr => by
    cases b
    · have e := cons_inj' hr
      rw [e.1, sel_rej_inj r l l' (Nat.succ.inj h) (Nat.succ.inj h') hs e.2]
    · have e := cons_inj' hs
      rw [e.1, sel_rej_inj r l l' (Nat.succ.inj h) (Nat.succ.inj h') e.2 hr]

theorem arr_inj (r : List Bool) (l l' : List α) (h : l.length = r.length) (h' : l'.length = r.length)
    (e : arr r l = arr r l') : l = l' := by
  have e2 := append_inj' (by rw [length_sel r l h, length_sel r l' h']) e
  exact sel_rej_inj r l l' h h' e2.1 e2.2

theorem kap_arr (r : List Bool) : ∀ (w : List (List Bool)), ColsLen r.length w →
    kap r.length (w.map (arr r)) = arr r (kap r.length w)
  | [], _ => (arr_rep 0 r).symm
  | c :: w, h => by
    show vadd (bv (arr r c)) (kap r.length (w.map (arr r))) = arr r (vadd (bv c) (kap r.length w))
    rw [kap_arr r w (colsLen_tail h), arr_vadd r _ _ (by rw [length_bv, h c (List.Mem.head _)])
      (length_kap _ w (colsLen_tail h)), arr_bv]

theorem bv_negL : ∀ (c : List Bool), vadd (bv (negL c)) (bv c) = rep c.length 1
  | [] => rfl
  | b :: c => by
    show (ind (!b) + ind b) :: vadd (bv (negL c)) (bv c) = 1 :: rep c.length 1
    rw [bv_negL c]
    cases b <;> rfl

theorem colsLen_negL {N : Nat} {w : List (List Bool)} (h : ColsLen N w) : ColsLen N (w.map negL) :=
  fun c hc => by
    have ⟨c', hc', e⟩ := mem_map_iff.1 hc
    rw [← e, length_negL]; exact h c' hc'

theorem kap_negL (N : Nat) : ∀ (w : List (List Bool)), ColsLen N w →
    vadd (kap N (w.map negL)) (kap N w) = rep N w.length
  | [], _ => by show vadd (rep N 0) (rep N 0) = rep N 0; rw [vadd_rep]
  | c :: w, h => by
    show vadd (vadd (bv (negL c)) (kap N (w.map negL))) (vadd (bv c) (kap N w)) = rep N (w.length + 1)
    have h1 := kap_negL N w (colsLen_tail h)
    have h2 := bv_negL c
    rw [h c (List.Mem.head _)] at h2
    rw [vadd_assoc, ← vadd_assoc (kap N (w.map negL)), vadd_comm (kap N (w.map negL)) (bv c),
      vadd_assoc, h1, ← vadd_assoc, h2, vadd_rep, Nat.add_comm]

theorem vadd_cancel : ∀ (N : Nat) (x : List Nat) (m : Nat), x.length = N →
    vadd x (rep N m) = rep N (m + m) → x = rep N m
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, _, h, _ => Nat.noConfusion h
  | _ + 1, [], _, h, _ => Nat.noConfusion h
  | N + 1, a :: x, m, h, e => by
    have e2 := cons_inj' e
    rw [add_right_cancel e2.1, vadd_cancel N x m (Nat.succ.inj h) e2.2]
    rfl

def zipApp : List (List Bool) → List (List Bool) → List (List Bool)
  | [], _ => []
  | _ :: _, [] => []
  | x :: X, y :: Y => (x ++ y) :: zipApp X Y

theorem bv_append (x y : List Bool) : bv (x ++ y) = bv x ++ bv y := map_append' _ x y

theorem kap_zipApp (n n' : Nat) : ∀ (X Y : List (List Bool)), X.length = Y.length → ColsLen n X →
    ColsLen n' Y → kap (n + n') (zipApp X Y) = kap n X ++ kap n' Y
  | [], [], _, _, _ => rep_add' 0 n n'
  | [], _ :: _, h, _, _ => Nat.noConfusion h
  | _ :: _, [], h, _, _ => Nat.noConfusion h
  | x :: X, y :: Y, h, hX, hY => by
    show vadd (bv (x ++ y)) (kap (n + n') (zipApp X Y)) = vadd (bv x) (kap n X) ++ vadd (bv y) (kap n' Y)
    rw [kap_zipApp n n' X Y (Nat.succ.inj h) (colsLen_tail hX) (colsLen_tail hY), bv_append,
      vadd_append _ _ _ _ (by rw [length_bv, length_kap n X (colsLen_tail hX), hX x (List.Mem.head _)])]

end BalancedGrid
