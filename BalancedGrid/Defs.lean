import BalancedGrid.Vec

/-!
# BalancedGrid.Defs: Concrete definition of balanced grid coloring count `B m n`, column sets `cols`, and sum representation `B_eq_lsum` (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => p a && allB p l

def allBits (k : Nat) : List (List Bool) := words [false, true] k

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => nthB l i

def rowCnt (i : Nat) (A : List (List Bool)) : Nat := cntT (A.map (fun c => nthB c i))

def rangeL : Nat → List Nat
  | 0 => []
  | k + 1 => rangeL k ++ [k]

def B (m n : Nat) : Nat :=
  ((words (allBits (2 * n)) (2 * m)).filter (fun A =>
    allB (fun c => decide (cntT c = n)) A && allB (fun i => decide (rowCnt i A = m)) (rangeL (2 * n)))).length

def cols (n : Nat) : List (List Bool) := (allBits (2 * n)).filter (fun c => decide (cntT c = n))

def r0 (n : Nat) : List Bool := rep n true ++ rep n false

def hdIs {α : Type} [DecidableEq α] (r : α) : List α → Bool
  | [] => false
  | c :: _ => decide (c = r)

def D (m n : Nat) : Nat :=
  lsum (words (cols n) (2 * m)) (fun A => ind (hdIs (r0 n) A && decide (kap (2 * n) A = rep (2 * n) m)))

theorem allB_iff {α : Type} {p : α → Bool} : ∀ {l : List α}, allB p l = true ↔ ∀ x, x ∈ l → p x = true
  | [] => ⟨fun _ _ h => absurd h (fun h => not_mem_nil h), fun _ => rfl⟩
  | a :: l => by
    show (p a && allB p l) = true ↔ _
    constructor
    · intro h x hx
      cases bool_cases (p a) with
      | inr h' => rw [h'] at h; exact absurd h (fun e => Bool.noConfusion e)
      | inl h' =>
        rw [h'] at h
        cases hx with
        | head => exact h'
        | tail _ hx => exact (allB_iff (l := l)).1 h x hx
    · intro h
      rw [h a (List.Mem.head _), (allB_iff (l := l)).2 (fun x hx => h x (List.Mem.tail _ hx))]
      rfl

theorem mem_rangeL : ∀ {N i : Nat}, i ∈ rangeL N ↔ i < N
  | 0, _ => ⟨fun h => absurd h (fun h => not_mem_nil h), fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | N + 1, i => by
    show i ∈ rangeL N ++ [N] ↔ i < N + 1
    constructor
    · intro h
      cases mem_append_iff.1 h with
      | inl h => exact Nat.lt_trans (mem_rangeL.1 h) (Nat.lt_succ_self N)
      | inr h =>
        cases h with
        | head => exact Nat.lt_succ_self N
        | tail _ h => exact absurd h (fun h => not_mem_nil h)
    · intro h
      cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with
      | inl e => rw [e]; exact mem_append_iff.2 (Or.inr (List.Mem.head _))
      | inr hl => exact mem_append_iff.2 (Or.inl (mem_rangeL.2 hl))

theorem nodup_bits : [false, true].Nodup :=
  nodup_cons_iff.2 ⟨fun h => by
    cases h with
    | tail _ h => exact not_mem_nil h,
    nodup_cons_iff.2 ⟨fun h => not_mem_nil h, nodup_nil⟩⟩

theorem mem_bits (b : Bool) : b ∈ [false, true] := by
  cases b
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

theorem mem_allBits {k : Nat} {c : List Bool} (h : c.length = k) : c ∈ allBits k :=
  mem_words.2 ⟨h, fun b _ => mem_bits b⟩

theorem mem_cols {n : Nat} {c : List Bool} : c ∈ cols n ↔ c.length = 2 * n ∧ cntT c = n := by
  constructor
  · intro h
    have h2 := mem_filter_iff.1 h
    exact ⟨length_of_words h2.1, of_decide_eq_true h2.2⟩
  · intro ⟨h1, h2⟩
    exact mem_filter_iff.2 ⟨mem_allBits h1, decide_eq_true h2⟩

theorem nodup_cols (n : Nat) : (cols n).Nodup := nodup_filter _ (nodup_words nodup_bits _)

theorem length_rep_true_false (n : Nat) : (r0 n).length = 2 * n := by
  show (rep n true ++ rep n false).length = 2 * n
  rw [length_append, length_rep, length_rep, Nat.two_mul]

theorem cntT_rep_true : ∀ n : Nat, cntT (rep n true) = n
  | 0 => rfl
  | n + 1 => by show 1 + cntT (rep n true) = n + 1; rw [cntT_rep_true n, Nat.add_comm]

theorem cntT_rep_false : ∀ n : Nat, cntT (rep n false) = 0
  | 0 => rfl
  | n + 1 => by show 0 + cntT (rep n false) = 0; rw [cntT_rep_false n]

theorem r0_mem (n : Nat) : r0 n ∈ cols n :=
  mem_cols.2 ⟨length_rep_true_false n, by
    show cntT (rep n true ++ rep n false) = n
    rw [cntT_append, cntT_rep_true, cntT_rep_false, Nat.add_zero]⟩

theorem colsLen_of_words {n L : Nat} {A : List (List Bool)} (h : A ∈ words (cols n) L) :
    ColsLen (2 * n) A := fun c hc => (mem_cols.1 (letter_of_words h c hc)).1

theorem nth_vadd : ∀ (u v : List Nat) (i : Nat), i < u.length → i < v.length →
    nth (vadd u v) i = nth u i + nth v i
  | [], _, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: u, _ :: v, i + 1, hu, hv => nth_vadd u v i (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hv)

theorem nth_bv : ∀ (c : List Bool) (i : Nat), nth (bv c) i = ind (nthB c i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: c, i + 1 => nth_bv c i

theorem nth_rep (x : Nat) : ∀ (N i : Nat), i < N → nth (rep N x) i = x
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | N + 1, i + 1, h => nth_rep x N i (Nat.lt_of_succ_lt_succ h)

theorem nth_kap (N : Nat) : ∀ (A : List (List Bool)) (i : Nat), ColsLen N A → i < N →
    nth (kap N A) i = rowCnt i A
  | [], i, _, hi => nth_rep 0 N i hi
  | c :: A, i, h, hi => by
    show nth (vadd (bv c) (kap N A)) i = ind (nthB c i) + rowCnt i A
    rw [nth_vadd _ _ i (by rw [length_bv, h c (List.Mem.head _)]; exact hi)
      (by rw [length_kap N A (colsLen_tail h)]; exact hi), nth_bv, nth_kap N A i (colsLen_tail h) hi]

theorem eq_rep_iff : ∀ (N : Nat) (v : List Nat) (m : Nat), v.length = N →
    ((∀ i, i < N → nth v i = m) ↔ v = rep N m)
  | 0, [], _, _ => ⟨fun _ => rfl, fun _ _ h => absurd h (Nat.not_succ_le_zero _)⟩
  | 0, _ :: _, _, h => Nat.noConfusion h
  | _ + 1, [], _, h => Nat.noConfusion h
  | N + 1, a :: v, m, h => by
    constructor
    · intro hi
      have h0 : a = m := hi 0 (Nat.succ_pos N)
      have h1 := (eq_rep_iff N v m (Nat.succ.inj h)).1 (fun i hl => hi (i + 1) (Nat.succ_lt_succ hl))
      rw [h0, h1]; rfl
    · intro e i hi
      rw [e]
      exact nth_rep m (N + 1) i hi

theorem rows_iff (N m : Nat) (A : List (List Bool)) (h : ColsLen N A) :
    allB (fun i => decide (rowCnt i A = m)) (rangeL N) = decide (kap N A = rep N m) := by
  have e := eq_rep_iff N (kap N A) m (length_kap N A h)
  cases bool_cases (allB (fun i => decide (rowCnt i A = m)) (rangeL N)) with
  | inl ht =>
    rw [ht]
    refine (decide_eq_true (e.1 (fun i hi => ?_))).symm
    rw [nth_kap N A i h hi]
    exact of_decide_eq_true (allB_iff.1 ht i (mem_rangeL.2 hi))
  | inr hf =>
    rw [hf]
    refine (decide_eq_false (fun he => ?_)).symm
    have h2 : allB (fun i => decide (rowCnt i A = m)) (rangeL N) = true :=
      allB_iff.2 (fun i hi => by
        rw [← nth_kap N A i h (mem_rangeL.1 hi)]
        exact decide_eq_true (e.2 he i (mem_rangeL.1 hi)))
    rw [hf] at h2
    exact Bool.noConfusion h2

theorem lsum_words_filter {α : Type} (p : α → Bool) (R : List α) :
    ∀ (L : Nat) (f : List α → Nat),
      lsum (words R L) (fun w => ind (allB p w) * f w) = lsum (words (R.filter p) L) f
  | 0, f => by show (1 * f []) + 0 = f [] + 0; rw [Nat.one_mul]
  | L + 1, f => by
    rw [lsum_words_succ, lsum_words_succ, lsum_filter]
    refine lsum_congr R (fun r _ => ?_)
    show lsum (words R L) (fun w => ind (p r && allB p w) * f (r :: w)) = _
    rw [lsum_congr (words R L) (g := fun w => ind (p r) * (ind (allB p w) * f (r :: w)))
      (fun w _ => by rw [ind_and]; nring [ind (p r), ind (allB p w), f (r :: w)])]
    rw [lsum_mul, lsum_words_filter p R L (fun w => f (r :: w))]

theorem B_eq_lsum (m n : Nat) :
    B m n = lsum (words (cols n) (2 * m)) (fun A => ind (decide (kap (2 * n) A = rep (2 * n) m))) := by
  unfold B
  rw [length_filter_eq]
  rw [lsum_congr (words (allBits (2 * n)) (2 * m))
    (g := fun A => ind (allB (fun c => decide (cntT c = n)) A) * ind (decide (kap (2 * n) A = rep (2 * n) m)))
    (fun A hA => by
      rw [ind_and]
      have hc : ColsLen (2 * n) A := fun c hc => length_of_words (letter_of_words hA c hc)
      rw [rows_iff (2 * n) m A hc])]
  exact lsum_words_filter _ (allBits (2 * n)) (2 * m) _

theorem count_bits : ∀ (L k : Nat), lsum (words [false, true] L) (fun c => ind (decide (cntT c = k))) = choose L k
  | 0, 0 => rfl
  | 0, k + 1 => by
    show ind (decide (0 = k + 1)) + 0 = 0
    rw [ind_dec_false (fun e => Nat.noConfusion e)]
  | L + 1, k => by
    rw [lsum_words_succ]
    show lsum (words [false, true] L) (fun c => ind (decide (0 + cntT c = k)))
      + (lsum (words [false, true] L) (fun c => ind (decide (1 + cntT c = k))) + 0) = choose (L + 1) k
    rw [Nat.add_zero, lsum_congr _ (g := fun c => ind (decide (cntT c = k))) (fun c _ => by rw [Nat.zero_add]),
      count_bits L k]
    cases k with
    | zero =>
      rw [lsum_zero _ (fun c _ => ind_dec_false (fun e => by
        rw [Nat.add_comm] at e; exact Nat.noConfusion e)), Nat.add_zero, choose_zero, choose_zero]
    | succ k =>
      rw [lsum_congr _ (g := fun c => ind (decide (cntT c = k))) (fun c _ => by
        rw [Nat.add_comm]
        exact Decidable.byCases (p := cntT c = k)
          (fun e => by rw [ind_dec_true e, ind_dec_true (by rw [e])])
          (fun ne => by rw [ind_dec_false ne, ind_dec_false (fun e => ne (Nat.succ.inj e))])),
        count_bits L k, Nat.add_comm]
      rfl

theorem length_cols (n : Nat) : (cols n).length = choose (2 * n) n := by
  unfold cols
  rw [length_filter_eq]
  exact count_bits (2 * n) n

end BalancedGrid
