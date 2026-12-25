import BalancedGrid.Arith

/-!
# BalancedGrid.List: Axiom-free list utilities, membership, `Nodup`, filtering, mapping, and cardinality bijections.
-/

namespace BalancedGrid.Base

variable {α β : Type}

theorem mem_cons_iff {x a : α} {l : List α} : x ∈ a :: l ↔ x = a ∨ x ∈ l :=
  ⟨fun h => by cases h with
    | head => exact Or.inl rfl
    | tail _ h => exact Or.inr h,
   fun h => by cases h with
    | inl h => rw [h]; exact List.Mem.head _
    | inr h => exact List.Mem.tail _ h⟩

theorem not_mem_nil {x : α} (h : x ∈ ([] : List α)) : False := by cases h

theorem mem_append_iff {x : α} {l l' : List α} : x ∈ l ++ l' ↔ x ∈ l ∨ x ∈ l' := by
  induction l with
  | nil => exact ⟨Or.inr, fun h => h.elim (fun h => (not_mem_nil h).elim) id⟩
  | cons a l ih =>
    constructor
    · intro h
      cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h => exact (ih.1 h).elim (fun h => Or.inl (List.Mem.tail _ h)) Or.inr
    · intro h
      cases h with
      | inl h =>
        cases h with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (ih.2 (Or.inl h))
      | inr h => exact List.Mem.tail _ (ih.2 (Or.inr h))

theorem mem_map_iff {f : α → β} {y : β} {l : List α} : y ∈ l.map f ↔ ∃ x, x ∈ l ∧ f x = y := by
  induction l with
  | nil => exact ⟨fun h => (not_mem_nil h).elim, fun ⟨_, h, _⟩ => (not_mem_nil h).elim⟩
  | cons a l ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨a, List.Mem.head _, rfl⟩
      | tail _ h => have ⟨x, hx, e⟩ := ih.1 h; exact ⟨x, List.Mem.tail _ hx, e⟩
    · intro ⟨x, hx, e⟩
      cases hx with
      | head => rw [← e]; exact List.Mem.head _
      | tail _ hx => exact List.Mem.tail _ (ih.2 ⟨x, hx, e⟩)

theorem mem_map_of {f : α → β} {x : α} {l : List α} (h : x ∈ l) : f x ∈ l.map f :=
  mem_map_iff.2 ⟨x, h, rfl⟩

theorem filter_cons_true {p : α → Bool} {a : α} (l : List α) (h : p a = true) :
    (a :: l).filter p = a :: l.filter p := by
  show (match p a with | true => a :: l.filter p | false => l.filter p) = _
  rw [h]

theorem filter_cons_false {p : α → Bool} {a : α} (l : List α) (h : p a = false) :
    (a :: l).filter p = l.filter p := by
  show (match p a with | true => a :: l.filter p | false => l.filter p) = _
  rw [h]

theorem bool_cases (b : Bool) : b = true ∨ b = false := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem mem_filter_iff {p : α → Bool} {x : α} {l : List α} :
    x ∈ l.filter p ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil => exact ⟨fun h => (not_mem_nil h).elim, fun h => h.1⟩
  | cons a l ih =>
    cases bool_cases (p a) with
    | inl hp =>
      rw [filter_cons_true l hp]
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _, hp⟩
        | tail _ h => exact ⟨List.Mem.tail _ (ih.1 h).1, (ih.1 h).2⟩
      · intro ⟨h, hx⟩
        cases h with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (ih.2 ⟨h, hx⟩)
    | inr hp =>
      rw [filter_cons_false l hp]
      constructor
      · intro h; exact ⟨List.Mem.tail _ (ih.1 h).1, (ih.1 h).2⟩
      · intro ⟨h, hx⟩
        cases h with
        | head => rw [hp] at hx; cases hx
        | tail _ h => exact ih.2 ⟨h, hx⟩

instance decMem [DecidableEq α] (x : α) : (l : List α) → Decidable (x ∈ l)
  | [] => isFalse (fun h => not_mem_nil h)
  | a :: l =>
    if h : x = a then isTrue (by rw [h]; exact List.Mem.head _)
    else match decMem x l with
      | isTrue h' => isTrue (List.Mem.tail _ h')
      | isFalse h' => isFalse (fun h2 => by
          cases h2 with
          | head => exact h rfl
          | tail _ h3 => exact h' h3)

theorem length_append (l l' : List α) : (l ++ l').length = l.length + l'.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    show (l ++ l').length + 1 = l.length + 1 + l'.length
    rw [ih, Nat.add_right_comm]

theorem length_map (f : α → β) (l : List α) : (l.map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show (l.map f).length + 1 = l.length + 1; rw [ih]

theorem length_filter_add (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases bool_cases (p a) with
    | inl h =>
      rw [filter_cons_true l h, filter_cons_false l (show (!p a) = false by rw [h]; rfl)]
      show (l.filter p).length + 1 + _ = l.length + 1
      rw [Nat.add_right_comm, ih]
    | inr h =>
      rw [filter_cons_false l h, filter_cons_true l (show (!p a) = true by rw [h]; rfl)]
      show (l.filter p).length + ((l.filter (fun x => !p x)).length + 1) = l.length + 1
      rw [← Nat.add_assoc, ih]

theorem length_filter_le (p : α → Bool) (l : List α) : (l.filter p).length ≤ l.length := by
  have h := length_filter_add p l
  lin [(l.filter p).length, (l.filter (fun x => !p x)).length, l.length] using h

theorem length_filter_le_add {p q r : α → Bool} (l : List α)
    (h : ∀ x, x ∈ l → p x = true → q x = true ∨ r x = true) :
    (l.filter p).length ≤ (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.Mem.tail _ hx))
    have ha := h a (List.Mem.head _)
    cases bool_cases (p a) with
    | inr hp =>
      rw [filter_cons_false l hp]
      refine Nat.le_trans ih' (Nat.add_le_add ?_ ?_)
      · cases bool_cases (q a) with
        | inl hq => rw [filter_cons_true l hq]; exact Nat.le_succ _
        | inr hq => rw [filter_cons_false l hq]; exact Nat.le_refl _
      · cases bool_cases (r a) with
        | inl hq => rw [filter_cons_true l hq]; exact Nat.le_succ _
        | inr hq => rw [filter_cons_false l hq]; exact Nat.le_refl _
    | inl hp =>
      rw [filter_cons_true l hp]
      show (l.filter p).length + 1 ≤ _
      cases bool_cases (q a) with
      | inl hq =>
        rw [filter_cons_true l hq]
        cases bool_cases (r a) with
        | inl hr =>
          rw [filter_cons_true l hr]
          show _ ≤ (l.filter q).length + 1 + ((l.filter r).length + 1)
          lin [(l.filter p).length, (l.filter q).length, (l.filter r).length] using ih'
        | inr hr =>
          rw [filter_cons_false l hr]
          show _ ≤ (l.filter q).length + 1 + (l.filter r).length
          lin [(l.filter p).length, (l.filter q).length, (l.filter r).length] using ih'
      | inr hq =>
        cases ha hp with
        | inl hq' => rw [hq] at hq'; cases hq'
        | inr hr =>
          rw [filter_cons_false l hq, filter_cons_true l hr]
          show _ ≤ (l.filter q).length + ((l.filter r).length + 1)
          lin [(l.filter p).length, (l.filter q).length, (l.filter r).length] using ih'

theorem filter_congr {p q : α → Bool} (l : List α) (h : ∀ x, x ∈ l → p x = q x) :
    l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.Mem.tail _ hx))
    have ha := h a (List.Mem.head _)
    cases bool_cases (p a) with
    | inl hp => rw [filter_cons_true l hp, filter_cons_true l (ha ▸ hp), ih']
    | inr hp => rw [filter_cons_false l hp, filter_cons_false l (ha ▸ hp), ih']

theorem filter_eq_self {p : α → Bool} (l : List α) (h : ∀ x, x ∈ l → p x = true) :
    l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [filter_cons_true l (h a (List.Mem.head _)), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem filter_eq_nil {p : α → Bool} (l : List α) (h : ∀ x, x ∈ l → p x = false) :
    l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [filter_cons_false l (h a (List.Mem.head _)), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem map_congr {f g : α → β} (l : List α) (h : ∀ x, x ∈ l → f x = g x) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a :: l.map f = g a :: l.map g
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem map_id_of {f : α → α} (l : List α) (h : ∀ x, x ∈ l → f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a :: l.map f = a :: l
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem nodup_nil : ([] : List α).Nodup := List.Pairwise.nil

theorem nodup_cons_iff {a : α} {l : List α} : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup := by
  constructor
  · intro h
    cases h with
    | cons h1 h2 => exact ⟨fun hm => h1 a hm rfl, h2⟩
  · intro ⟨h1, h2⟩
    exact List.Pairwise.cons (fun b hb e => h1 (by rw [e]; exact hb)) h2

theorem nodup_append {l l' : List α} (h : l.Nodup) (h' : l'.Nodup)
    (hd : ∀ x, x ∈ l → x ∈ l' → False) : (l ++ l').Nodup := by
  induction l with
  | nil => exact h'
  | cons a l ih =>
    have h2 := nodup_cons_iff.1 h
    refine nodup_cons_iff.2 ⟨fun hm => ?_, ih h2.2 (fun x hx => hd x (List.Mem.tail _ hx))⟩
    cases mem_append_iff.1 hm with
    | inl hm => exact h2.1 hm
    | inr hm => exact hd a (List.Mem.head _) hm

theorem nodup_append_left {l l' : List α} (h : (l ++ l').Nodup) : l.Nodup := by
  induction l with
  | nil => exact nodup_nil
  | cons a l ih =>
    have h2 := nodup_cons_iff.1 h
    exact nodup_cons_iff.2 ⟨fun hm => h2.1 (mem_append_iff.2 (Or.inl hm)), ih h2.2⟩

theorem nodup_append_right {l l' : List α} (h : (l ++ l').Nodup) : l'.Nodup := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih (nodup_cons_iff.1 h).2

theorem nodup_append_disj {l l' : List α} (h : (l ++ l').Nodup) {x : α} (hx : x ∈ l)
    (hx' : x ∈ l') : False := by
  induction l with
  | nil => exact not_mem_nil hx
  | cons a l ih =>
    have h2 := nodup_cons_iff.1 h
    cases hx with
    | head => exact h2.1 (mem_append_iff.2 (Or.inr hx'))
    | tail _ hx => exact ih h2.2 hx

theorem nodup_map {f : α → β} {l : List α}
    (hf : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact nodup_nil
  | cons a l ih =>
    have h2 := nodup_cons_iff.1 h
    refine nodup_cons_iff.2 ⟨fun hm => ?_,
      ih (fun x hx y hy => hf x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)) h2.2⟩
    have ⟨x, hx, e⟩ := mem_map_iff.1 hm
    have e' := hf x (List.Mem.tail _ hx) a (List.Mem.head _) e
    rw [e'] at hx
    exact h2.1 hx

theorem nodup_of_map {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact nodup_nil
  | cons a l ih =>
    have h2 := nodup_cons_iff.1 h
    exact nodup_cons_iff.2 ⟨fun hm => h2.1 (mem_map_of hm), ih h2.2⟩

theorem nodup_filter (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact nodup_nil
  | cons a l ih =>
    have h2 := nodup_cons_iff.1 h
    cases bool_cases (p a) with
    | inl hp =>
      rw [filter_cons_true l hp]
      exact nodup_cons_iff.2 ⟨fun hm => h2.1 (mem_filter_iff.1 hm).1, ih h2.2⟩
    | inr hp => rw [filter_cons_false l hp]; exact ih h2.2

theorem length_le_of_subset {l : List α} (h : l.Nodup) :
    ∀ {l' : List α}, (∀ x, x ∈ l → x ∈ l') → l.length ≤ l'.length := by
  induction l with
  | nil => exact fun _ => Nat.zero_le _
  | cons a l ih =>
    intro l' hs
    have h2 := nodup_cons_iff.1 h
    have ⟨s, t, e⟩ := List.append_of_mem (hs a (List.Mem.head _))
    have h3 : l.length ≤ (s ++ t).length := by
      refine ih h2.2 (fun x hx => ?_)
      have h4 := hs x (List.Mem.tail _ hx)
      rw [e] at h4
      cases mem_append_iff.1 h4 with
      | inl h4 => exact mem_append_iff.2 (Or.inl h4)
      | inr h4 =>
        cases h4 with
        | head => exact (h2.1 hx).elim
        | tail _ h4 => exact mem_append_iff.2 (Or.inr h4)
    rw [e, length_append]
    rw [length_append] at h3
    show l.length + 1 ≤ s.length + (t.length + 1)
    exact Nat.succ_le_succ h3

theorem length_eq_of_mem_iff {l l' : List α} (h : l.Nodup) (h' : l'.Nodup)
    (hm : ∀ x, x ∈ l ↔ x ∈ l') : l.length = l'.length :=
  Nat.le_antisymm (length_le_of_subset h (fun x => (hm x).1))
    (length_le_of_subset h' (fun x => (hm x).2))

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ dedup l then dedup l else a :: dedup l

theorem mem_dedup [DecidableEq α] {x : α} {l : List α} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    unfold dedup
    split
    · rename_i h
      constructor
      · intro hx; exact List.Mem.tail _ (ih.1 hx)
      · intro hx
        cases hx with
        | head => exact h
        | tail _ hx => exact ih.2 hx
    · constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hx => exact List.Mem.tail _ (ih.1 hx)
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hx => exact List.Mem.tail _ (ih.2 hx)

theorem nodup_dedup [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact nodup_nil
  | cons a l ih =>
    unfold dedup
    split
    · exact ih
    · rename_i h
      exact nodup_cons_iff.2 ⟨h, ih⟩

theorem exists_or_forall (p : α → Bool) (l : List α) :
    (∃ x, x ∈ l ∧ p x = true) ∨ (∀ x, x ∈ l → p x = false) := by
  induction l with
  | nil => exact Or.inr (fun x h => (not_mem_nil h).elim)
  | cons a l ih =>
    cases bool_cases (p a) with
    | inl h => exact Or.inl ⟨a, List.Mem.head _, h⟩
    | inr h =>
      cases ih with
      | inl h' => have ⟨x, hx, hp⟩ := h'; exact Or.inl ⟨x, List.Mem.tail _ hx, hp⟩
      | inr h' =>
        refine Or.inr (fun x hx => ?_)
        cases hx with
        | head => exact h
        | tail _ hx => exact h' x hx

theorem any_iff {p : α → Bool} {l : List α} : l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true := by
  induction l with
  | nil => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (not_mem_nil h).elim⟩
  | cons a l ih =>
    show (p a || l.any p) = true ↔ _
    cases bool_cases (p a) with
    | inl h => rw [h]; exact ⟨fun _ => ⟨a, List.Mem.head _, h⟩, fun _ => rfl⟩
    | inr h =>
      rw [h]
      constructor
      · intro h1; have ⟨x, hx, hp⟩ := ih.1 h1; exact ⟨x, List.Mem.tail _ hx, hp⟩
      · intro ⟨x, hx, hp⟩
        cases hx with
        | head => rw [h] at hp; cases hp
        | tail _ hx => exact ih.2 ⟨x, hx, hp⟩

theorem all_iff {p : α → Bool} {l : List α} : l.all p = true ↔ ∀ x, x ∈ l → p x = true := by
  induction l with
  | nil => exact ⟨fun _ x h => (not_mem_nil h).elim, fun _ => rfl⟩
  | cons a l ih =>
    show (p a && l.all p) = true ↔ _
    constructor
    · intro h x hx
      have h' := and_true_split h
      cases hx with
      | head => exact h'.1
      | tail _ hx => exact ih.1 h'.2 x hx
    · intro h
      rw [h a (List.Mem.head _), ih.2 (fun x hx => h x (List.Mem.tail _ hx))]; rfl

theorem mem_flatMap_iff {f : α → List β} {y : β} {l : List α} :
    y ∈ l.flatMap f ↔ ∃ x, x ∈ l ∧ y ∈ f x := by
  induction l with
  | nil => exact ⟨fun h => (not_mem_nil h).elim, fun ⟨_, h, _⟩ => (not_mem_nil h).elim⟩
  | cons a l ih =>
    show y ∈ f a ++ l.flatMap f ↔ _
    constructor
    · intro h
      cases mem_append_iff.1 h with
      | inl h => exact ⟨a, List.Mem.head _, h⟩
      | inr h => have ⟨x, hx, hy⟩ := ih.1 h; exact ⟨x, List.Mem.tail _ hx, hy⟩
    · intro ⟨x, hx, hy⟩
      cases hx with
      | head => exact mem_append_iff.2 (Or.inl hy)
      | tail _ hx => exact mem_append_iff.2 (Or.inr (ih.2 ⟨x, hx, hy⟩))

section Uni
variable [DecidableEq α]

def uni (a b : List α) : List α := a ++ b.filter (fun x => !decide (x ∈ a))

def cap (a b : List α) : List α := b.filter (fun x => decide (x ∈ a))

theorem mem_cap {a b : List α} {x : α} : x ∈ cap a b ↔ x ∈ a ∧ x ∈ b :=
  ⟨fun h => ⟨of_decide_eq_true (mem_filter_iff.1 h).2, (mem_filter_iff.1 h).1⟩,
    fun h => mem_filter_iff.2 ⟨h.2, decide_eq_true h.1⟩⟩

theorem mem_uni {a b : List α} {x : α} : x ∈ uni a b ↔ x ∈ a ∨ x ∈ b := by
  constructor
  · intro h
    cases mem_append_iff.1 h with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (mem_filter_iff.1 h).1
  · intro h
    by_cases ha : x ∈ a
    · exact mem_append_iff.2 (Or.inl ha)
    · cases h with
      | inl h => exact (ha h).elim
      | inr h =>
        exact mem_append_iff.2 (Or.inr (mem_filter_iff.2 ⟨h, by rw [decide_eq_false ha]; rfl⟩))

theorem nodup_uni {a b : List α} (ha : a.Nodup) (hb : b.Nodup) : (uni a b).Nodup := by
  refine nodup_append ha (nodup_filter _ hb) (fun x hx hx' => ?_)
  have h := (mem_filter_iff.1 hx').2
  rw [decide_eq_true hx] at h; cases h

theorem nodup_cap {a b : List α} (hb : b.Nodup) : (cap a b).Nodup := nodup_filter _ hb

theorem length_uni_add_cap (a b : List α) :
    (uni a b).length + (cap a b).length = a.length + b.length := by
  have h := length_filter_add (fun x => decide (x ∈ a)) b
  show (a ++ b.filter (fun x => !decide (x ∈ a))).length
    + (b.filter (fun x => decide (x ∈ a))).length = _
  rw [length_append, Nat.add_assoc, Nat.add_comm (b.filter _).length, h]

end Uni

end BalancedGrid.Base
