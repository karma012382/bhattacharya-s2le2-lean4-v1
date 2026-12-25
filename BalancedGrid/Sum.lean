import BalancedGrid.List
import BalancedGrid.Choose

/-!
# BalancedGrid.Sum: Finite sums over lists (`lsum`), indicator functions (`ind`), and divisibility lemmas (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

variable {α β : Type}

def ind (b : Bool) : Nat := cond b 1 0

def lsum : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + lsum l f

def Dv (K x : Nat) : Prop := ∃ c, x = K * c

theorem lsum_nil (f : α → Nat) : lsum [] f = 0 := rfl

theorem lsum_cons (a : α) (l : List α) (f : α → Nat) : lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_append (f : α → Nat) : ∀ (l l' : List α), lsum (l ++ l') f = lsum l f + lsum l' f
  | [], l' => (Nat.zero_add _).symm
  | a :: l, l' => by
    show f a + lsum (l ++ l') f = (f a + lsum l f) + lsum l' f
    rw [lsum_append f l l', Nat.add_assoc]

theorem lsum_congr {f g : α → Nat} : ∀ (l : List α), (∀ x, x ∈ l → f x = g x) → lsum l f = lsum l g
  | [], _ => rfl
  | a :: l, h => by
    show f a + lsum l f = g a + lsum l g
    rw [h a (List.Mem.head _), lsum_congr l (fun x hx => h x (List.Mem.tail _ hx))]

theorem lsum_map (g : α → β) (f : β → Nat) :
    ∀ l : List α, lsum (l.map g) f = lsum l (fun x => f (g x))
  | [] => rfl
  | a :: l => by
    show f (g a) + lsum (l.map g) f = f (g a) + lsum l (fun x => f (g x))
    rw [lsum_map g f l]

theorem lsum_add (f g : α → Nat) :
    ∀ l : List α, lsum l (fun x => f x + g x) = lsum l f + lsum l g
  | [] => rfl
  | a :: l => by
    show (f a + g a) + lsum l (fun x => f x + g x) = (f a + lsum l f) + (g a + lsum l g)
    rw [lsum_add f g l]
    nring [f a, g a, lsum l f, lsum l g]

theorem lsum_mul (c : Nat) (f : α → Nat) :
    ∀ l : List α, lsum l (fun x => c * f x) = c * lsum l f
  | [] => (Nat.mul_zero c).symm
  | a :: l => by
    show c * f a + lsum l (fun x => c * f x) = c * (f a + lsum l f)
    rw [lsum_mul c f l, Nat.mul_add]

theorem lsum_mul_right (c : Nat) (f : α → Nat) :
    ∀ l : List α, lsum l (fun x => f x * c) = lsum l f * c
  | [] => (Nat.zero_mul c).symm
  | a :: l => by
    show f a * c + lsum l (fun x => f x * c) = (f a + lsum l f) * c
    rw [lsum_mul_right c f l, BalancedGrid.Base.add_mul]

theorem lsum_const (c : Nat) : ∀ l : List α, lsum l (fun _ => c) = l.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: l => by
    show c + lsum l (fun _ => c) = (l.length + 1) * c
    rw [lsum_const c l, Nat.succ_mul, Nat.add_comm]

theorem lsum_zero {f : α → Nat} : ∀ l : List α, (∀ x, x ∈ l → f x = 0) → lsum l f = 0
  | [], _ => rfl
  | a :: l, h => by
    show f a + lsum l f = 0
    rw [h a (List.Mem.head _), lsum_zero l (fun x hx => h x (List.Mem.tail _ hx))]

theorem lsum_swap (f : α → β → Nat) (l' : List β) :
    ∀ l : List α, lsum l (fun x => lsum l' (fun y => f x y)) = lsum l' (fun y => lsum l (fun x => f x y))
  | [] => (lsum_zero l' (fun _ _ => rfl)).symm
  | a :: l => by
    show lsum l' (fun y => f a y) + lsum l (fun x => lsum l' (fun y => f x y))
      = lsum l' (fun y => f a y + lsum l (fun x => f x y))
    rw [lsum_swap f l' l, lsum_add]

theorem lsum_le {f g : α → Nat} : ∀ (l : List α), (∀ x, x ∈ l → f x ≤ g x) → lsum l f ≤ lsum l g
  | [], _ => Nat.le_refl 0
  | a :: l, h => Nat.add_le_add (h a (List.Mem.head _))
      (lsum_le l (fun x hx => h x (List.Mem.tail _ hx)))

theorem ind_true : ind true = 1 := rfl
theorem ind_false : ind false = 0 := rfl

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by
  cases a <;> cases b <;> rfl

theorem ind_not_add (b : Bool) (x : Nat) : ind b * x + ind (!b) * x = x := by
  cases b
  · show 0 * x + 1 * x = x
    rw [Nat.zero_mul, Nat.one_mul, Nat.zero_add]
  · show 1 * x + 0 * x = x
    rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero]

theorem ind_dec_true {p : Prop} [Decidable p] (h : p) : ind (decide p) = 1 := by
  rw [decide_eq_true h]; rfl

theorem ind_dec_false {p : Prop} [Decidable p] (h : ¬ p) : ind (decide p) = 0 := by
  rw [decide_eq_false h]; rfl

theorem length_filter_eq (p : α → Bool) : ∀ l : List α, (l.filter p).length = lsum l (fun x => ind (p x))
  | [] => rfl
  | a :: l => by
    cases bool_cases (p a) with
    | inl h =>
      rw [filter_cons_true l h]
      show (l.filter p).length + 1 = ind (p a) + lsum l (fun x => ind (p x))
      rw [h, length_filter_eq p l, Nat.add_comm]; rfl
    | inr h =>
      rw [filter_cons_false l h]
      show (l.filter p).length = ind (p a) + lsum l (fun x => ind (p x))
      rw [h, length_filter_eq p l]
      exact (Nat.zero_add _).symm

theorem lsum_filter (p : α → Bool) (f : α → Nat) :
    ∀ l : List α, lsum (l.filter p) f = lsum l (fun x => ind (p x) * f x)
  | [] => rfl
  | a :: l => by
    cases bool_cases (p a) with
    | inl h =>
      rw [filter_cons_true l h]
      show f a + lsum (l.filter p) f = ind (p a) * f a + lsum l (fun x => ind (p x) * f x)
      rw [h, lsum_filter p f l, ind_true, Nat.one_mul]
    | inr h =>
      rw [filter_cons_false l h]
      show lsum (l.filter p) f = ind (p a) * f a + lsum l (fun x => ind (p x) * f x)
      rw [h, lsum_filter p f l, ind_false, Nat.zero_mul, Nat.zero_add]

theorem lsum_split (p : α → Bool) (f : α → Nat) (l : List α) :
    lsum l f = lsum l (fun x => ind (p x) * f x) + lsum l (fun x => ind (!p x) * f x) := by
  rw [← lsum_add]
  exact lsum_congr l (fun x _ => (ind_not_add (p x) (f x)).symm)

def memB [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: l => decide (x = a) || memB x l

theorem memB_true [DecidableEq α] {x : α} : ∀ {l : List α}, memB x l = true → x ∈ l
  | [], h => absurd h (fun e => Bool.noConfusion e)
  | a :: l, h => by
    show x ∈ a :: l
    have h' : (decide (x = a) || memB x l) = true := h
    cases bool_cases (decide (x = a)) with
    | inl ha => rw [of_decide_eq_true ha]; exact List.Mem.head _
    | inr ha =>
      rw [ha] at h'
      exact List.Mem.tail _ (memB_true h')

theorem memB_of_mem [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ l → memB x l = true
  | [], h => absurd h (fun h => not_mem_nil h)
  | a :: l, h => by
    show (decide (x = a) || memB x l) = true
    cases h with
    | head => rw [decide_eq_true rfl]; rfl
    | tail _ h => rw [memB_of_mem h]; cases decide (x = a) <;> rfl

theorem memB_false [DecidableEq α] {x : α} {l : List α} (h : memB x l = false) : x ∉ l :=
  fun hm => absurd (memB_of_mem hm) (by rw [h]; exact fun e => Bool.noConfusion e)

theorem lsum_erase [DecidableEq α] (f : α → Nat) (a : α) :
    ∀ (l : List α), l.Nodup → a ∈ l →
      lsum l f = f a + lsum (l.filter (fun x => !decide (x = a))) f
  | [], _, h => absurd h (fun h => not_mem_nil h)
  | b :: l, hn, hm => by
    have h2 := nodup_cons_iff.1 hn
    exact Decidable.byCases (p := b = a)
      (fun e => by
        rw [filter_cons_false l (show (!decide (b = a)) = false by rw [decide_eq_true e]; rfl)]
        rw [filter_eq_self l (fun x hx => show (!decide (x = a)) = true from by
          rw [decide_eq_false (fun e' => h2.1 (by rw [e, ← e']; exact hx))]; rfl)]
        rw [← e]; rfl)
      (fun ne => by
        rw [filter_cons_true l (show (!decide (b = a)) = true by rw [decide_eq_false ne]; rfl)]
        have hm' : a ∈ l := by
          cases hm with
          | head => exact absurd rfl ne
          | tail _ h => exact h
        show f b + lsum l f = f a + (f b + lsum (l.filter (fun x => !decide (x = a))) f)
        rw [lsum_erase f a l h2.2 hm', Nat.add_left_comm])

theorem length_erase [DecidableEq α] (a : α) (l : List α) (hn : l.Nodup) (hm : a ∈ l) :
    l.length = (l.filter (fun x => !decide (x = a))).length + 1 := by
  have h := lsum_erase (fun _ => 1) a l hn hm
  rw [lsum_const, lsum_const, Nat.mul_one, Nat.mul_one] at h
  rw [h, Nat.add_comm]

theorem lsum_perm [DecidableEq α] (f : α → Nat) :
    ∀ (l l' : List α), l.Nodup → l'.Nodup → (∀ x, x ∈ l ↔ x ∈ l') → lsum l f = lsum l' f
  | [], l', _, _, hm => by
    cases l' with
    | nil => rfl
    | cons b l' => exact absurd ((hm b).2 (List.Mem.head _)) (fun h => not_mem_nil h)
  | a :: l, l', hn, hn', hm => by
    have h2 := nodup_cons_iff.1 hn
    have ha : a ∈ l' := (hm a).1 (List.Mem.head _)
    rw [lsum_erase f a l' hn' ha]
    show f a + lsum l f = _
    rw [lsum_perm f l _ h2.2 (nodup_filter _ hn') (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)]
    · refine mem_filter_iff.2 ⟨(hm x).1 (List.Mem.tail _ hx), ?_⟩
      rw [decide_eq_false (fun e => h2.1 (by rw [← e]; exact hx))]; rfl
    · have h3 := mem_filter_iff.1 hx
      have h4 := (hm x).2 h3.1
      cases h4 with
      | head =>
        have h5 : (!decide (a = a)) = true := h3.2
        rw [decide_eq_true rfl] at h5
        exact absurd h5 (fun e => Bool.noConfusion e)
      | tail _ h => exact h

theorem mem_of_sub_len [DecidableEq α] {l l' : List α} (hn : l.Nodup) (hn' : l'.Nodup)
    (hs : ∀ x, x ∈ l → x ∈ l') (hlen : l'.length ≤ l.length) : ∀ y, y ∈ l' → y ∈ l := by
  intro y hy
  cases bool_cases (memB y l) with
  | inl h => exact memB_true h
  | inr h =>
    have hy' := memB_false h
    have h1 : l.length ≤ (l'.filter (fun x => !decide (x = y))).length :=
      length_le_of_subset hn (fun x hx => mem_filter_iff.2 ⟨hs x hx, by
        rw [decide_eq_false (fun e => hy' (by rw [← e]; exact hx))]; rfl⟩)
    have h2 := length_erase y l' hn' hy
    exact absurd (Nat.le_trans hlen h1) (by rw [h2]; exact Nat.not_succ_le_self _)

theorem lsum_inj_self [DecidableEq α] (φ : α → α) (f : α → Nat) (l : List α) (hn : l.Nodup)
    (hmap : ∀ x, x ∈ l → φ x ∈ l) (hinj : ∀ x, x ∈ l → ∀ y, y ∈ l → φ x = φ y → x = y) :
    lsum l (fun x => f (φ x)) = lsum l f := by
  rw [← lsum_map]
  have hn2 : (l.map φ).Nodup := nodup_map hinj hn
  have hs : ∀ x, x ∈ l.map φ → x ∈ l := fun x hx => by
    have ⟨y, hy, e⟩ := mem_map_iff.1 hx
    rw [← e]; exact hmap y hy
  refine lsum_perm f _ _ hn2 hn (fun x => ⟨hs x, ?_⟩)
  exact mem_of_sub_len hn2 hn hs (by rw [length_map]; exact Nat.le_refl _) x

theorem lsum_point [DecidableEq α] (f : α → Nat) (a : α) :
    ∀ (l : List α), l.Nodup → a ∈ l → lsum l (fun x => ind (decide (x = a)) * f x) = f a := by
  intro l hn hm
  rw [lsum_erase _ a l hn hm, ind_dec_true rfl, Nat.one_mul]
  rw [lsum_zero _ (fun x hx => by
    have h := (mem_filter_iff.1 hx).2
    cases bool_cases (decide (x = a)) with
    | inl e => rw [e] at h; exact absurd h (fun e => Bool.noConfusion e)
    | inr e => rw [e]; exact Nat.zero_mul _)]
  rfl

theorem lsum_cong (K : Nat) {f g : α → Nat} :
    ∀ l : List α, (∀ x, x ∈ l → ∃ c, f x = g x + K * c) → ∃ C, lsum l f = lsum l g + K * C
  | [], _ => ⟨0, rfl⟩
  | a :: l, h => by
    have ⟨c, hc⟩ := h a (List.Mem.head _)
    have ⟨C, hC⟩ := lsum_cong K l (fun x hx => h x (List.Mem.tail _ hx))
    refine ⟨c + C, ?_⟩
    show f a + lsum l f = (g a + lsum l g) + K * (c + C)
    rw [hc, hC, Nat.mul_add]
    nring [g a, lsum l g, K * c, K * C]

theorem dv_lsum (K : Nat) {f : α → Nat} :
    ∀ l : List α, (∀ x, x ∈ l → Dv K (f x)) → Dv K (lsum l f)
  | [], _ => ⟨0, (Nat.mul_zero K).symm⟩
  | a :: l, h => by
    have ⟨c, hc⟩ := h a (List.Mem.head _)
    have ⟨C, hC⟩ := dv_lsum K l (fun x hx => h x (List.Mem.tail _ hx))
    exact ⟨c + C, by show f a + lsum l f = K * (c + C); rw [hc, hC, Nat.mul_add]⟩

theorem dv_add {K x y : Nat} (hx : Dv K x) (hy : Dv K y) : Dv K (x + y) := by
  have ⟨c, hc⟩ := hx
  have ⟨d, hd⟩ := hy
  exact ⟨c + d, by rw [hc, hd, Nat.mul_add]⟩

theorem dv_mul_right {K x : Nat} (hx : Dv K x) (y : Nat) : Dv K (x * y) := by
  have ⟨c, hc⟩ := hx
  exact ⟨c * y, by rw [hc]; nring [K, c, y]⟩

theorem dv_trans {K K' x : Nat} (h : Dv K K') (hx : Dv K' x) : Dv K x := by
  have ⟨c, hc⟩ := h
  have ⟨d, hd⟩ := hx
  exact ⟨c * d, by rw [hd, hc]; nring [K, c, d]⟩

end BalancedGrid
