import BalancedGrid.Defs

/-!
# BalancedGrid.Symm: Entry-wise balanced matrix predicate (`IsBal`), counting uniqueness (`b1_count`), and transpose symmetry `B m n = B n m` (`c1_symm`) (axiom-free).
-/

namespace BalancedGrid.Symm
open BalancedGrid.Base BalancedGrid

def at' {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, j + 1 => at' d l j

def ent (A : List (List Bool)) (i j : Nat) : Bool := at' false (at' [] A j) i

def cntUpto (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cntUpto f k + (match f k with | true => 1 | false => 0)

def IsBal (m n : Nat) (A : List (List Bool)) : Prop :=
  (A.length = 2 * m ∧ ∀ c, c ∈ A → c.length = 2 * n) ∧
  (∀ i, i < 2 * n → cntUpto (fun j => ent A i j) (2 * m) = m) ∧
  (∀ j, j < 2 * m → cntUpto (fun i => ent A i j) (2 * n) = n)

theorem cnt_congr {f g : Nat → Bool} : ∀ k, (∀ i, i < k → f i = g i) → cntUpto f k = cntUpto g k
  | 0, _ => rfl
  | k + 1, h => by
    show cntUpto f k + _ = cntUpto g k + _
    rw [cnt_congr k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cnt_shift (f : Nat → Bool) : ∀ k, cntUpto f (k + 1) = ind (f 0) + cntUpto (fun i => f (i + 1)) k
  | 0 => by
    show 0 + _ = ind (f 0) + 0
    rw [Nat.zero_add, Nat.add_zero]
    cases f 0 <;> rfl
  | k + 1 => by
    show cntUpto f (k + 1) + _ = ind (f 0) + (cntUpto (fun i => f (i + 1)) k + _)
    rw [cnt_shift f k, Nat.add_assoc]

theorem cnt_list : ∀ c : List Bool, cntUpto (fun i => at' false c i) c.length = cntT c
  | [] => rfl
  | b :: c => by
    show cntUpto (fun i => at' false (b :: c) i) (c.length + 1) = ind b + cntT c
    rw [cnt_shift, ← cnt_list c]
    rfl

theorem at_nthB : ∀ (c : List Bool) (i : Nat), nthB c i = at' false c i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: c, i + 1 => at_nthB c i

theorem cnt_row (i : Nat) : ∀ A : List (List Bool), cntUpto (fun j => ent A i j) A.length = rowCnt i A
  | [] => rfl
  | c :: A => by
    show cntUpto (fun j => ent (c :: A) i j) (A.length + 1) = ind (nthB c i) + rowCnt i A
    rw [cnt_shift, ← cnt_row i A, at_nthB]
    rfl

theorem at_mem {α : Type} (d : α) : ∀ (l : List α) (j : Nat), j < l.length → at' d l j ∈ l
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, j + 1, h => List.Mem.tail _ (at_mem d l j (Nat.lt_of_succ_lt_succ h))

theorem mem_at {α : Type} (d : α) : ∀ (l : List α) (x : α), x ∈ l → ∃ j, j < l.length ∧ at' d l j = x
  | [], _, h => absurd h (fun h => not_mem_nil h)
  | _ :: l, x, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ h =>
      have ⟨j, hj, e⟩ := mem_at d l x h
      exact ⟨j + 1, Nat.succ_lt_succ hj, e⟩

def BL (m n : Nat) : List (List (List Bool)) :=
  (words (allBits (2 * n)) (2 * m)).filter (fun A =>
    allB (fun c => decide (cntT c = n)) A && allB (fun i => decide (rowCnt i A = m)) (rangeL (2 * n)))

theorem B_eq_BL (m n : Nat) : B m n = (BL m n).length := rfl

theorem nodup_BL (m n : Nat) : (BL m n).Nodup :=
  nodup_filter _ (nodup_words (nodup_words nodup_bits _) _)

theorem and_true_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> first
    | exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩

theorem mem_BL (m n : Nat) (A : List (List Bool)) : A ∈ BL m n ↔ IsBal m n A := by
  constructor
  · intro h
    have h1 := mem_filter_iff.1 h
    have hl : A.length = 2 * m := length_of_words h1.1
    have hc : ∀ c, c ∈ A → c.length = 2 * n := fun c hc => length_of_words (letter_of_words h1.1 c hc)
    have h2 := and_true_iff.1 h1.2
    refine ⟨⟨hl, hc⟩, fun i hi => ?_, fun j hj => ?_⟩
    · rw [← hl, cnt_row]
      exact of_decide_eq_true (allB_iff.1 h2.2 i (mem_rangeL.2 hi))
    · have hm : at' [] A j ∈ A := at_mem [] A j (by rw [hl]; exact hj)
      have e := cnt_list (at' [] A j)
      rw [hc _ hm] at e
      exact e.trans (of_decide_eq_true (allB_iff.1 h2.1 _ hm))
  · intro ⟨⟨hl, hc⟩, hr, hco⟩
    refine mem_filter_iff.2 ⟨mem_words.2 ⟨hl, fun c hcA => mem_allBits (hc c hcA)⟩, and_true_iff.2 ⟨?_, ?_⟩⟩
    · refine allB_iff.2 (fun c hcA => decide_eq_true ?_)
      have ⟨j, hj, e⟩ := mem_at [] A c hcA
      have h3 := hco j (by rw [← hl]; exact hj)
      have h4 := cnt_list c
      rw [hc c hcA] at h4
      rw [← h4, ← e]
      exact h3
    · refine allB_iff.2 (fun i hi => decide_eq_true ?_)
      rw [← cnt_row, hl]
      exact hr i (mem_rangeL.1 hi)

theorem b1_count (m n : Nat) (L : List (List (List Bool))) (hn : L.Nodup) (hL : ∀ A, A ∈ L ↔ IsBal m n A) :
    L.length = B m n :=
  length_eq_of_mem_iff hn (nodup_BL m n) (fun A => (hL A).trans (mem_BL m n A).symm)

theorem b2_exists (m n : Nat) : ∃ L : List (List (List Bool)), L.Nodup ∧ (∀ A, A ∈ L ↔ IsBal m n A) ∧ L.length = B m n :=
  ⟨BL m n, nodup_BL m n, mem_BL m n, rfl⟩

def tab {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | k + 1 => f 0 :: tab (fun i => f (i + 1)) k

theorem length_tab {α : Type} : ∀ (f : Nat → α) (k : Nat), (tab f k).length = k
  | _, 0 => rfl
  | f, k + 1 => by show (tab _ k).length + 1 = k + 1; rw [length_tab (fun i => f (i + 1)) k]

theorem at_tab {α : Type} (d : α) : ∀ (f : Nat → α) (k j : Nat), j < k → at' d (tab f k) j = f j
  | _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _, _ + 1, 0, _ => rfl
  | f, k + 1, j + 1, h => at_tab d (fun i => f (i + 1)) k j (Nat.lt_of_succ_lt_succ h)

theorem ext_at {α : Type} (d : α) : ∀ (l l' : List α), l.length = l'.length →
    (∀ j, j < l.length → at' d l j = at' d l' j) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: l, y :: l', h, e => by
    have e0 : x = y := e 0 (Nat.succ_pos _)
    have e1 := ext_at d l l' (Nat.succ.inj h) (fun j hj => e (j + 1) (Nat.succ_lt_succ hj))
    rw [e0, e1]

def tr (m n : Nat) (A : List (List Bool)) : List (List Bool) :=
  tab (fun i => tab (fun j => ent A i j) (2 * m)) (2 * n)

theorem ent_tr (m n : Nat) (A : List (List Bool)) {i j : Nat} (hi : i < 2 * n) (hj : j < 2 * m) :
    ent (tr m n A) j i = ent A i j := by
  show at' false (at' [] (tr m n A) i) j = _
  unfold tr
  rw [at_tab [] _ (2 * n) i hi, at_tab false _ (2 * m) j hj]

theorem tr_bal {m n : Nat} {A : List (List Bool)} (h : IsBal m n A) : IsBal n m (tr m n A) := by
  refine ⟨⟨length_tab _ _, fun c hc => ?_⟩, fun j hj => ?_, fun i hi => ?_⟩
  · have ⟨i, hi, e⟩ := mem_at [] _ c hc
    rw [← e]
    have hi' : i < 2 * n := by
      have h1 : (tr m n A).length = 2 * n := length_tab _ _
      rw [h1] at hi; exact hi
    show (at' [] (tab (fun i => tab (fun j => ent A i j) (2 * m)) (2 * n)) i).length = 2 * m
    rw [at_tab [] _ (2 * n) i hi']
    exact length_tab _ _
  · exact (cnt_congr (2 * n) (fun i hi => ent_tr m n A hi hj)).trans (h.2.2 j hj)
  · exact (cnt_congr (2 * m) (fun j hj => ent_tr m n A hi hj)).trans (h.2.1 i hi)

theorem ext_ent {m n : Nat} {A A' : List (List Bool)} (h : IsBal m n A) (h' : IsBal m n A')
    (e : ∀ i, i < 2 * n → ∀ j, j < 2 * m → ent A i j = ent A' i j) : A = A' := by
  refine ext_at [] A A' (h.1.1.trans h'.1.1.symm) (fun j hj => ?_)
  have hj' : j < A'.length := by rw [h'.1.1, ← h.1.1]; exact hj
  have h1 := h.1.2 _ (at_mem [] A j hj)
  have h2 := h'.1.2 _ (at_mem [] A' j hj')
  refine ext_at false _ _ (h1.trans h2.symm) (fun i hi => ?_)
  exact e i (by rw [← h1]; exact hi) j (by rw [← h.1.1]; exact hj)

theorem c1_symm (m n : Nat) : B m n = B n m := by
  have hnd : ((BL m n).map (tr m n)).Nodup :=
    nodup_map (fun A hA A' hA' e => by
      have h := (mem_BL m n A).1 hA
      have h' := (mem_BL m n A').1 hA'
      refine ext_ent h h' (fun i hi j hj => ?_)
      rw [← ent_tr m n A hi hj, ← ent_tr m n A' hi hj, e]) (nodup_BL m n)
  have key := b1_count n m _ hnd (fun C => by
    constructor
    · intro h
      have ⟨A, hA, e⟩ := mem_map_iff.1 h
      rw [← e]
      exact tr_bal ((mem_BL m n A).1 hA)
    · intro h
      refine mem_map_iff.2 ⟨tr n m C, (mem_BL m n _).2 (tr_bal h), ?_⟩
      refine ext_ent (tr_bal (tr_bal h)) h (fun i hi j hj => ?_)
      rw [ent_tr m n (tr n m C) hj hi, ent_tr n m C hi hj])
  rw [length_map] at key
  exact key

end BalancedGrid.Symm
