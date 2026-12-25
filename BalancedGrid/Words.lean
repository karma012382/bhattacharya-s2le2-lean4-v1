import BalancedGrid.Sum

/-!
# BalancedGrid.Words: Fixed-length word enumeration (`words`) and summation identities over words (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

variable {α β : Type}

theorem append_nil' : ∀ (l : List α), l ++ [] = l
  | [] => rfl
  | a :: l => by show a :: (l ++ []) = a :: l; rw [append_nil' l]

theorem append_assoc' : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => by show x :: ((a ++ b) ++ c) = x :: (a ++ (b ++ c)); rw [append_assoc' a b c]

def hdD (d : α) : List α → α
  | [] => d
  | x :: _ => x

def tlL : List α → List α
  | [] => []
  | _ :: t => t

theorem cons_inj' {a b : α} {l l' : List α} (h : a :: l = b :: l') : a = b ∧ l = l' :=
  ⟨congrArg (hdD a) h, congrArg tlL h⟩

theorem append_inj' : ∀ {x x' y y' : List α}, x.length = x'.length → x ++ y = x' ++ y' → x = x' ∧ y = y'
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], _, _, hl, _ => Nat.noConfusion hl
  | a :: x, b :: x', y, y', hl, h => by
    have h1 := cons_inj' h
    have h2 := append_inj' (Nat.succ.inj hl) h1.2
    rw [h1.1, h2.1]
    exact ⟨rfl, h2.2⟩

def rep (k : Nat) (x : α) : List α :=
  match k with
  | 0 => []
  | k + 1 => x :: rep k x

theorem length_rep (x : α) : ∀ k, (rep k x).length = k
  | 0 => rfl
  | k + 1 => by show (rep k x).length + 1 = k + 1; rw [length_rep x k]

theorem rep_add (x : α) : ∀ a b, rep (a + b) x = rep b x ++ rep a x
  | a, 0 => rfl
  | a, b + 1 => by show x :: rep (a + b) x = x :: (rep b x ++ rep a x); rw [rep_add x a b]

theorem mem_rep {x y : α} : ∀ {k}, y ∈ rep k x → y = x
  | 0, h => absurd h (fun h => not_mem_nil h)
  | _ + 1, h => by
    cases h with
    | head => rfl
    | tail _ h => exact mem_rep h

theorem eq_nil_of_length {l : List α} (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact Nat.noConfusion h

def bindL : List α → (α → List β) → List β
  | [], _ => []
  | a :: l, g => g a ++ bindL l g

theorem lsum_bindL (g : α → List β) (f : β → Nat) :
    ∀ l : List α, lsum (bindL l g) f = lsum l (fun x => lsum (g x) f)
  | [] => rfl
  | a :: l => by
    show lsum (g a ++ bindL l g) f = lsum (g a) f + lsum l (fun x => lsum (g x) f)
    rw [lsum_append, lsum_bindL g f l]

theorem mem_bindL {g : α → List β} {y : β} :
    ∀ {l : List α}, y ∈ bindL l g ↔ ∃ x, x ∈ l ∧ y ∈ g x
  | [] => ⟨fun h => absurd h (fun h => not_mem_nil h), fun ⟨_, h, _⟩ => absurd h (fun h => not_mem_nil h)⟩
  | a :: l => by
    show y ∈ g a ++ bindL l g ↔ _
    constructor
    · intro h
      cases mem_append_iff.1 h with
      | inl h => exact ⟨a, List.Mem.head _, h⟩
      | inr h =>
        have ⟨x, hx, hy⟩ := (mem_bindL (l := l)).1 h
        exact ⟨x, List.Mem.tail _ hx, hy⟩
    · intro ⟨x, hx, hy⟩
      cases hx with
      | head => exact mem_append_iff.2 (Or.inl hy)
      | tail _ hx => exact mem_append_iff.2 (Or.inr ((mem_bindL (l := l)).2 ⟨x, hx, hy⟩))

theorem nodup_bindL {g : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ x, x ∈ l → (g x).Nodup) →
      (∀ x, x ∈ l → ∀ x', x' ∈ l → ∀ y, y ∈ g x → y ∈ g x' → x = x') → (bindL l g).Nodup
  | [], _, _, _ => nodup_nil
  | a :: l, hn, hg, hd => by
    have h2 := nodup_cons_iff.1 hn
    refine nodup_append (hg a (List.Mem.head _))
      (nodup_bindL h2.2 (fun x hx => hg x (List.Mem.tail _ hx))
        (fun x hx x' hx' y hy hy' => hd x (List.Mem.tail _ hx) x' (List.Mem.tail _ hx') y hy hy'))
      (fun y hy hy' => ?_)
    have ⟨x, hx, hyx⟩ := (mem_bindL (l := l)).1 hy'
    have e := hd a (List.Mem.head _) x (List.Mem.tail _ hx) y hy hyx
    rw [← e] at hx
    exact h2.1 hx

def words (R : List α) : Nat → List (List α)
  | 0 => [[]]
  | L + 1 => bindL R (fun r => (words R L).map (fun w => r :: w))

theorem lsum_words_zero (R : List α) (f : List α → Nat) : lsum (words R 0) f = f [] :=
  Nat.add_zero _

theorem lsum_words_succ (R : List α) (L : Nat) (f : List α → Nat) :
    lsum (words R (L + 1)) f = lsum R (fun r => lsum (words R L) (fun w => f (r :: w))) := by
  show lsum (bindL R _) f = _
  rw [lsum_bindL]
  exact lsum_congr R (fun r _ => lsum_map _ _ _)

theorem mem_words {R : List α} : ∀ {L : Nat} {w : List α},
    w ∈ words R L ↔ w.length = L ∧ ∀ x, x ∈ w → x ∈ R
  | 0, w => by
    constructor
    · intro h
      cases h with
      | head => exact ⟨rfl, fun x hx => absurd hx (fun h => not_mem_nil h)⟩
      | tail _ h => exact absurd h (fun h => not_mem_nil h)
    · intro ⟨h, _⟩
      rw [eq_nil_of_length h]
      exact List.Mem.head _
  | L + 1, w => by
    show w ∈ bindL R _ ↔ _
    constructor
    · intro hb
      have ⟨r, hr, hw⟩ := mem_bindL.1 hb
      have ⟨w', hw', e⟩ := mem_map_iff.1 hw
      have h := (mem_words (L := L)).1 hw'
      rw [← e]
      refine ⟨by show w'.length + 1 = L + 1; rw [h.1], fun x hx => ?_⟩
      cases hx with
      | head => exact hr
      | tail _ hx => exact h.2 x hx
    · intro ⟨hl, hm⟩
      cases w with
      | nil => exact Nat.noConfusion hl
      | cons r w' =>
        exact mem_bindL.2 ⟨r, hm r (List.Mem.head _), mem_map_of ((mem_words (L := L)).2
          ⟨Nat.succ.inj hl, fun x hx => hm x (List.Mem.tail _ hx)⟩)⟩

theorem nodup_words {R : List α} (hR : R.Nodup) : ∀ L : Nat, (words R L).Nodup
  | 0 => nodup_cons_iff.2 ⟨fun h => not_mem_nil h, nodup_nil⟩
  | L + 1 => by
    refine nodup_bindL hR (fun r _ => nodup_map (fun x _ y _ e => (cons_inj' e).2) (nodup_words hR L))
      (fun r _ r' _ y hy hy' => ?_)
    have ⟨w, _, e⟩ := mem_map_iff.1 hy
    have ⟨w', _, e'⟩ := mem_map_iff.1 hy'
    rw [← e'] at e
    exact (cons_inj' e).1

theorem length_of_words {R : List α} {L : Nat} {w : List α} (h : w ∈ words R L) : w.length = L :=
  (mem_words.1 h).1

theorem letter_of_words {R : List α} {L : Nat} {w : List α} (h : w ∈ words R L) :
    ∀ x, x ∈ w → x ∈ R :=
  (mem_words.1 h).2

theorem lsum_words_add (R : List α) (L2 : Nat) :
    ∀ (L1 : Nat) (f : List α → Nat),
      lsum (words R (L2 + L1)) f = lsum (words R L1) (fun x => lsum (words R L2) (fun y => f (x ++ y)))
  | 0, f => by
    show lsum (words R L2) f = lsum (words R L2) (fun y => f ([] ++ y)) + 0
    rfl
  | L1 + 1, f => by
    show lsum (words R ((L2 + L1) + 1)) f = _
    rw [lsum_words_succ, lsum_words_succ]
    refine lsum_congr R (fun r _ => ?_)
    rw [lsum_words_add R L2 L1 (fun z => f (r :: z))]
    rfl

theorem lsum_words_map [DecidableEq α] (R : List α) (hR : R.Nodup) (φ : α → α)
    (hmap : ∀ x, x ∈ R → φ x ∈ R) (hinj : ∀ x, x ∈ R → ∀ y, y ∈ R → φ x = φ y → x = y) :
    ∀ (L : Nat) (f : List α → Nat), lsum (words R L) (fun w => f (w.map φ)) = lsum (words R L) f
  | 0, _ => rfl
  | L + 1, f => by
    rw [lsum_words_succ, lsum_words_succ]
    show lsum R (fun r => lsum (words R L) (fun w => f (φ r :: w.map φ))) = _
    rw [lsum_congr R (fun r _ => lsum_words_map R hR φ hmap hinj L (fun w => f (φ r :: w)))]
    exact lsum_inj_self φ (fun c => lsum (words R L) (fun w => f (c :: w))) R hR hmap hinj

def zipC : List α → List (List α) → List (List α)
  | [], _ => []
  | _ :: _, [] => []
  | b :: h, x :: t => (b :: x) :: zipC h t

theorem lsum_words_zip (B : List α) (n : Nat) :
    ∀ (L : Nat) (F : List (List α) → Nat),
      lsum (words (words B (n + 1)) L) F
        = lsum (words B L) (fun h => lsum (words (words B n) L) (fun t => F (zipC h t)))
  | 0, F => by
    show F [] + 0 = (F (zipC [] []) + 0) + 0
    rfl
  | L + 1, F => by
    rw [lsum_words_succ]
    show lsum (bindL B (fun b => (words B n).map (fun x => b :: x))) _ = _
    rw [lsum_bindL, lsum_words_succ]
    refine lsum_congr B (fun b _ => ?_)
    rw [lsum_map]
    show lsum (words B n) (fun x => lsum (words (words B (n + 1)) L) (fun w => F ((b :: x) :: w)))
      = lsum (words B L) (fun h => lsum (words (words B n) (L + 1)) (fun t => F (zipC (b :: h) t)))
    rw [lsum_congr (words B n) (fun x _ => lsum_words_zip B n L (fun w => F ((b :: x) :: w)))]
    rw [lsum_congr (words B L) (fun h _ => lsum_words_succ (words B n) L (fun t => F (zipC (b :: h) t)))]
    exact lsum_swap _ _ _

end BalancedGrid
