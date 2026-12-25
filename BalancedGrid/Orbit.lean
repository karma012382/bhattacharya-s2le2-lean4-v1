import BalancedGrid.Words

/-!
# BalancedGrid.Orbit: Free cyclic rotation orbits on words and 2-power divisibility lemmas (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

variable {α : Type}

def iter (τ : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter τ k (τ x)

theorem iter_succ' (τ : α → α) : ∀ (k : Nat) (x : α), iter τ (k + 1) x = τ (iter τ k x)
  | 0, _ => rfl
  | k + 1, x => iter_succ' τ k (τ x)

theorem iter_add (τ : α → α) : ∀ (a b : Nat) (x : α), iter τ (a + b) x = iter τ a (iter τ b x)
  | _, 0, _ => rfl
  | a, b + 1, x => iter_add τ a b (τ x)

theorem iter_mul (τ : α → α) (x : α) (d : Nat) (h : iter τ d x = x) :
    ∀ k : Nat, iter τ (d * k) x = x
  | 0 => rfl
  | k + 1 => by
    show iter τ (d * k + d) x = x
    rw [iter_add, h, iter_mul τ x d h k]

theorem iter_two (τ : α → α) : ∀ (k : Nat) (x : α), iter (fun y => τ (τ y)) k x = iter τ (2 * k) x
  | 0, _ => rfl
  | k + 1, x => by
    show iter (fun y => τ (τ y)) k (τ (τ x)) = iter τ (2 * k + 2) x
    rw [iter_two τ k (τ (τ x))]
    rfl

theorem iter_mem (τ : α → α) (X : List α) (hc : ∀ x, x ∈ X → τ x ∈ X) :
    ∀ (k : Nat) (x : α), x ∈ X → iter τ k x ∈ X
  | 0, _, h => h
  | k + 1, x, h => iter_mem τ X hc k (τ x) (hc x h)

theorem iter_inv (τ : α → α) (f : α → Nat) (X : List α) (hc : ∀ x, x ∈ X → τ x ∈ X)
    (hf : ∀ x, x ∈ X → f (τ x) = f x) : ∀ (k : Nat) (x : α), x ∈ X → f (iter τ k x) = f x
  | 0, _, _ => rfl
  | k + 1, x, h => by
    show f (iter τ k (τ x)) = f x
    rw [iter_inv τ f X hc hf k (τ x) (hc x h), hf x h]

theorem pow2_succ (e : Nat) : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by
  show 2 ^ e * 2 = 2 ^ e + 2 ^ e
  nring [2 ^ e]

theorem pow2_add (a : Nat) : ∀ b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pow2_add a b]
    nring [2 ^ a, 2 ^ b]

theorem pow2_pos : ∀ e : Nat, 1 ≤ 2 ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    rw [pow2_succ]
    have h := pow2_pos e
    lin [2 ^ e] using h

theorem double_inj {a b : Nat} (h : a + a = b + b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hl => exact absurd h (Nat.ne_of_lt (Nat.add_lt_add hl hl))
  | inr hg =>
    cases Nat.eq_or_lt_of_le hg with
    | inl e => exact e.symm
    | inr hl => exact absurd h.symm (Nat.ne_of_lt (Nat.add_lt_add hl hl))

theorem half_lt {q K : Nat} (h : 2 * q < K * 2) : q < K := by
  cases Nat.lt_or_ge q K with
  | inl hl => exact hl
  | inr hg =>
    have h2 := Nat.mul_le_mul_left 2 hg
    exact absurd h (by intro h3; lin [q, K] using h2, h3)

theorem parity (d : Nat) : ∃ q, d = 2 * q ∨ d = 2 * q + 1 := by
  induction d with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ d ih =>
    have ⟨q, hq⟩ := ih
    cases hq with
    | inl h => exact ⟨q, Or.inr (by rw [h])⟩
    | inr h => exact ⟨q + 1, Or.inl (by rw [h]; nring [q])⟩

theorem period : ∀ (e : Nat) (τ : α → α) (x : α) (d : Nat), 0 < d → d < 2 ^ (e + 1) →
    iter τ d x = x → iter τ (2 ^ (e + 1)) x = x → iter τ (2 ^ e) x = x
  | 0, τ, x, d, h0, h1, hd, _ => by
    cases d with
    | zero => exact absurd h0 (Nat.lt_irrefl 0)
    | succ d =>
      cases d with
      | zero => exact hd
      | succ d =>
        have h1' : d + 2 < 2 := h1
        exact absurd h1' (by intro h; lin [d] using h)
  | e + 1, τ, x, d, h0, h1, hd, hK => by
    have ⟨q, hq⟩ := parity d
    cases hq with
    | inr hodd =>
      have h2 := iter_mul τ x d hd (2 ^ (e + 1))
      have h3 := iter_mul τ x (2 ^ (e + 2)) hK q
      have e1 : d * 2 ^ (e + 1) = 2 ^ (e + 1) + 2 ^ (e + 2) * q := by
        rw [hodd]
        show (2 * q + 1) * 2 ^ (e + 1) = 2 ^ (e + 1) + 2 ^ (e + 1) * 2 * q
        nring [q, 2 ^ (e + 1)]
      rw [e1, iter_add, h3] at h2
      exact h2
    | inl hev =>
      have hq0 : 0 < q := by
        cases q with
        | zero => rw [hev] at h0; exact absurd h0 (Nat.lt_irrefl 0)
        | succ q => exact Nat.succ_pos q
      have hq1 : q < 2 ^ (e + 1) := by
        have h1' : d < 2 ^ (e + 1) * 2 := h1
        rw [hev] at h1'
        exact half_lt h1'
      have hd' : iter (fun y => τ (τ y)) q x = x := by rw [iter_two, ← hev]; exact hd
      have hK' : iter (fun y => τ (τ y)) (2 ^ (e + 1)) x = x := by
        rw [iter_two]
        have e2 : 2 * 2 ^ (e + 1) = 2 ^ (e + 1 + 1) := by
          show 2 * 2 ^ (e + 1) = 2 ^ (e + 1) * 2
          exact Nat.mul_comm _ _
        rw [e2]; exact hK
      have h := period e (fun y => τ (τ y)) x q hq0 hq1 hd' hK'
      rw [iter_two] at h
      have e3 : 2 * 2 ^ e = 2 ^ (e + 1) := Nat.mul_comm _ _
      rw [e3] at h
      exact h

def orbL (τ : α → α) (x : α) : Nat → Nat → List α
  | _, 0 => []
  | i, k + 1 => iter τ i x :: orbL τ x (i + 1) k

theorem mem_orbL (τ : α → α) (x : α) : ∀ (i k : Nat) (y : α),
    y ∈ orbL τ x i k → ∃ j, i ≤ j ∧ j < i + k ∧ y = iter τ j x
  | _, 0, _, h => absurd h (fun h => not_mem_nil h)
  | i, k + 1, y, h => by
    cases h with
    | head =>
      refine ⟨i, Nat.le_refl i, ?_, rfl⟩
      lin [i, k]
    | tail _ h =>
      have ⟨j, h1, h2, h3⟩ := mem_orbL τ x (i + 1) k y h
      refine ⟨j, ?_, ?_, h3⟩
      · lin [i, j] using h1
      · lin [i, j, k] using h2

theorem orbL_mem (τ : α → α) (x : α) : ∀ (i k j : Nat), i ≤ j → j < i + k → iter τ j x ∈ orbL τ x i k
  | _, 0, _, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)
  | i, k + 1, j, h1, h2 => by
    cases Nat.eq_or_lt_of_le h1 with
    | inl e => rw [← e]; exact List.Mem.head _
    | inr h => exact List.Mem.tail _ (orbL_mem τ x (i + 1) k j h (by lin [i, j, k] using h2))

theorem length_orbL (τ : α → α) (x : α) : ∀ (i k : Nat), (orbL τ x i k).length = k
  | _, 0 => rfl
  | i, k + 1 => by show (orbL τ x (i + 1) k).length + 1 = k + 1; rw [length_orbL τ x (i + 1) k]

theorem nodup_orbL (τ : α → α) (x : α) :
    ∀ (i k : Nat), (∀ j1 j2, i ≤ j1 → j1 < j2 → j2 < i + k → iter τ j1 x ≠ iter τ j2 x) →
      (orbL τ x i k).Nodup
  | _, 0, _ => nodup_nil
  | i, k + 1, h => by
    refine nodup_cons_iff.2 ⟨fun hm => ?_, nodup_orbL τ x (i + 1) k (fun j1 j2 a b c =>
      h j1 j2 (by lin [i, j1] using a) b (by lin [i, j2, k] using c))⟩
    have ⟨j, h1, h2, h3⟩ := mem_orbL τ x (i + 1) k _ hm
    exact h i j (Nat.le_refl i) (by lin [i, j] using h1) (by lin [i, j, k] using h2) h3

theorem lsum_filter_split (p : α → Bool) (f : α → Nat) (l : List α) :
    lsum l f = lsum (l.filter p) f + lsum (l.filter (fun x => !p x)) f := by
  rw [lsum_filter, lsum_filter]
  exact lsum_split p f l

theorem free_div [DecidableEq α] (τ : α → α) (e : Nat) (f : α → Nat) :
    ∀ (N : Nat) (X : List α), X.length ≤ N → X.Nodup → (∀ x, x ∈ X → τ x ∈ X) →
      (∀ x, x ∈ X → iter τ (2 ^ (e + 1)) x = x) → (∀ x, x ∈ X → iter τ (2 ^ e) x ≠ x) →
      (∀ x, x ∈ X → f (τ x) = f x) → Dv (2 ^ (e + 1)) (lsum X f)
  | _, [], _, _, _, _, _, _ => ⟨0, (Nat.mul_zero _).symm⟩
  | 0, _ :: _, hl, _, _, _, _, _ => absurd hl (Nat.not_succ_le_zero _)
  | N + 1, x :: X0, hl, hn, hc, hK, hfix, hf => by

    generalize hXdef : x :: X0 = X at hl hn hc hK hfix hf
    have hx : x ∈ X := by rw [← hXdef]; exact List.Mem.head _
    have hKpos := pow2_pos (e + 1)
    have ⟨K', hK'⟩ : ∃ K', 2 ^ (e + 1) = K' + 1 := by
      cases h : 2 ^ (e + 1) with
      | zero => rw [h] at hKpos; exact absurd hKpos (Nat.not_succ_le_zero 0)
      | succ K' => exact ⟨K', rfl⟩
    let O := orbL τ x 0 (2 ^ (e + 1))

    have hOn : O.Nodup := nodup_orbL τ x 0 _ (fun j1 j2 _ h12 h2 e12 => by
      have ⟨d, hd⟩ := Nat.le.dest h12
      have hy := iter_mem τ X hc j1 x hx
      have e4 : j2 = (d + 1) + j1 := by rw [← hd]; nring [j1, d]
      rw [e4, iter_add] at e12
      have hdK : d + 1 < 2 ^ (e + 1) := by lin [j1, j2, d, 2 ^ (e + 1)] using hd, h2
      exact hfix _ hy (period e τ _ (d + 1) (Nat.succ_pos d) hdK e12.symm (hK _ hy)))
    have hOX : ∀ y, y ∈ O → y ∈ X := fun y hy => by
      have ⟨j, _, _, e5⟩ := mem_orbL τ x 0 _ y hy
      rw [e5]; exact iter_mem τ X hc j x hx

    let X' := X.filter (fun y => !memB y O)
    have hsplit := lsum_filter_split (fun y => memB y O) f X
    have hin : lsum (X.filter (fun y => memB y O)) f = lsum O f :=
      lsum_perm f _ _ (nodup_filter _ hn) hOn (fun y => ⟨fun h => memB_true (mem_filter_iff.1 h).2,
        fun h => mem_filter_iff.2 ⟨hOX y h, memB_of_mem h⟩⟩)
    have hconst : lsum O f = 2 ^ (e + 1) * f x := by
      rw [lsum_congr O (g := fun _ => f x) (fun y hy => by
        have ⟨j, _, _, e5⟩ := mem_orbL τ x 0 _ y hy
        rw [e5]; exact iter_inv τ f X hc hf j x hx), lsum_const, length_orbL, Nat.mul_comm]
    have hlenO : (X.filter (fun y => memB y O)).length = 2 ^ (e + 1) := by
      rw [length_eq_of_mem_iff (nodup_filter _ hn) hOn (fun y => ⟨fun h => memB_true (mem_filter_iff.1 h).2,
        fun h => mem_filter_iff.2 ⟨hOX y h, memB_of_mem h⟩⟩), length_orbL]
    have hlen2 := length_filter_add (fun y => memB y O) X
    rw [hlenO] at hlen2
    have hX'len : X'.length ≤ N := by
      have h6 : X'.length + 2 ^ (e + 1) ≤ N + 1 := by
        show (X.filter (fun y => !memB y O)).length + 2 ^ (e + 1) ≤ N + 1
        rw [Nat.add_comm, hlen2]; exact hl
      lin [X'.length, 2 ^ (e + 1), N] using h6, hKpos
    have hsub : ∀ y, y ∈ X' → y ∈ X ∧ y ∉ O := fun y hy => by
      have h7 := mem_filter_iff.1 hy
      refine ⟨h7.1, fun hm => ?_⟩
      have h8 : (!memB y O) = true := h7.2
      rw [memB_of_mem hm] at h8
      exact absurd h8 (fun e => Bool.noConfusion e)
    have hc' : ∀ y, y ∈ X' → τ y ∈ X' := fun y hy => by
      have h9 := hsub y hy
      refine mem_filter_iff.2 ⟨hc y h9.1, ?_⟩
      cases bool_cases (memB (τ y) O) with
      | inr h => rw [h]; rfl
      | inl h =>
        exfalso
        have ⟨j, _, hj2, e6⟩ := mem_orbL τ x 0 _ _ (memB_true h)
        have hyK : iter τ K' (τ y) = y := by
          have := hK y h9.1
          rw [hK'] at this
          exact this
        rw [e6, ← iter_add] at hyK
        cases j with
        | zero =>
          apply h9.2
          rw [← hyK]
          exact orbL_mem τ x 0 _ _ (Nat.zero_le _) (by rw [hK']; lin [K'])
        | succ j =>
          have e7 : K' + (j + 1) = j + (K' + 1) := by nring [K', j]
          rw [e7, iter_add, ← hK', hK x hx] at hyK
          apply h9.2
          rw [← hyK]
          exact orbL_mem τ x 0 _ _ (Nat.zero_le _) (by lin [j, 2 ^ (e + 1)] using hj2)
    have hIH := free_div τ e f N X' hX'len (nodup_filter _ hn) hc'
      (fun y hy => hK y (hsub y hy).1) (fun y hy => hfix y (hsub y hy).1) (fun y hy => hf y (hsub y hy).1)
    have ⟨C, hC⟩ := hIH
    refine ⟨f x + C, ?_⟩
    rw [hsplit, hin, hconst]
    show 2 ^ (e + 1) * f x + lsum X' f = _
    rw [hC, Nat.mul_add]

theorem inv_parity [DecidableEq α] (τ : α → α) (f : α → Nat) (X : List α) (hn : X.Nodup)
    (hc : ∀ x, x ∈ X → τ x ∈ X) (hinv : ∀ x, x ∈ X → τ (τ x) = x) (hf : ∀ x, x ∈ X → f (τ x) = f x) :
    ∃ C, lsum X f = lsum (X.filter (fun x => decide (τ x = x))) f + 2 * C := by
  have hs := lsum_filter_split (fun x => decide (τ x = x)) f X
  let Y := X.filter (fun x => !decide (τ x = x))
  have hY : ∀ y, y ∈ Y → y ∈ X ∧ τ y ≠ y := fun y hy => by
    have h := mem_filter_iff.1 hy
    refine ⟨h.1, fun e => ?_⟩
    have h2 : (!decide (τ y = y)) = true := h.2
    rw [decide_eq_true e] at h2
    exact absurd h2 (fun e => Bool.noConfusion e)
  have hd := free_div τ 0 f Y.length Y (Nat.le_refl _) (nodup_filter _ hn)
    (fun y hy => by
      have h := hY y hy
      refine mem_filter_iff.2 ⟨hc y h.1, ?_⟩
      rw [decide_eq_false (fun e => h.2 (by
        have h3 := hinv y h.1
        rw [e] at h3
        rw [← h3, e]))]
      rfl)
    (fun y hy => hinv y (hY y hy).1) (fun y hy => (hY y hy).2) (fun y hy => hf y (hY y hy).1)
  have ⟨C, hC⟩ := hd
  exact ⟨C, by rw [hs]; show _ + lsum Y f = _; rw [hC]⟩

def rot1 : List α → List α
  | [] => []
  | a :: l => l ++ [a]

def takeL : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, a :: l => a :: takeL k l

def dropL : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, _ :: l => dropL k l

theorem take_append : ∀ (x y : List α), takeL x.length (x ++ y) = x
  | [], _ => rfl
  | a :: x, y => by show a :: takeL x.length (x ++ y) = a :: x; rw [take_append x y]

theorem drop_append : ∀ (x y : List α), dropL x.length (x ++ y) = y
  | [], _ => rfl
  | _ :: x, y => drop_append x y

theorem take_drop : ∀ (k : Nat) (w : List α), takeL k w ++ dropL k w = w
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: l => by show a :: (takeL k l ++ dropL k l) = a :: l; rw [take_drop k l]

theorem length_take : ∀ (k : Nat) (w : List α), k ≤ w.length → (takeL k w).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: l, h => by
    show (takeL k l).length + 1 = k + 1
    rw [length_take k l (Nat.le_of_succ_le_succ h)]

theorem rot_append : ∀ (x y : List α), iter rot1 x.length (x ++ y) = y ++ x
  | [], y => (append_nil' y).symm
  | a :: x, y => by
    show iter rot1 x.length ((x ++ y) ++ [a]) = y ++ a :: x
    rw [append_assoc', rot_append x (y ++ [a]), append_assoc']
    rfl

theorem rot_full (w : List α) : iter rot1 w.length w = w := by
  have h := rot_append w []
  rw [append_nil'] at h
  exact h

theorem length_rot1 : ∀ (w : List α), (rot1 w).length = w.length
  | [] => rfl
  | a :: l => by show (l ++ [a]).length = l.length + 1; rw [length_append]; rfl

theorem mem_rot1 {x : α} : ∀ {w : List α}, x ∈ rot1 w → x ∈ w
  | [], h => h
  | a :: l, h => by
    cases mem_append_iff.1 h with
    | inl h => exact List.Mem.tail _ h
    | inr h =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact absurd h (fun h => not_mem_nil h)

theorem rot1_words {R : List α} {L : Nat} {w : List α} (h : w ∈ words R L) : rot1 w ∈ words R L :=
  mem_words.2 ⟨by rw [length_rot1]; exact length_of_words h,
    fun x hx => letter_of_words h x (mem_rot1 hx)⟩

theorem rot1_sq : ∀ (z : List α), ∃ z', z'.length = z.length ∧ rot1 (z ++ z) = z' ++ z'
  | [] => ⟨[], rfl, rfl⟩
  | a :: z => ⟨z ++ [a], by rw [length_append]; rfl, by
      show (z ++ a :: z) ++ [a] = (z ++ [a]) ++ (z ++ [a])
      rw [append_assoc', append_assoc']
      rfl⟩

theorem iter_rot_sq : ∀ (k : Nat) (z : List α), ∃ z', z'.length = z.length ∧ iter rot1 k (z ++ z) = z' ++ z'
  | 0, z => ⟨z, rfl, rfl⟩
  | k + 1, z => by
    have ⟨z1, h1, e1⟩ := rot1_sq z
    have ⟨z2, h2, e2⟩ := iter_rot_sq k z1
    exact ⟨z2, by rw [h2, h1], by show iter rot1 k (rot1 (z ++ z)) = _; rw [e1, e2]⟩

def sqB [DecidableEq α] (h : Nat) (w : List α) : Bool := decide (takeL h w = dropL h w)

theorem sqB_app [DecidableEq α] (x y : List α) : sqB x.length (x ++ y) = decide (y = x) := by
  show decide (takeL x.length (x ++ y) = dropL x.length (x ++ y)) = _
  rw [take_append, drop_append]
  exact Decidable.byCases (p := y = x)
    (fun e => by rw [decide_eq_true e, decide_eq_true e.symm])
    (fun ne => by rw [decide_eq_false ne, decide_eq_false (fun e => ne e.symm)])

theorem rot_step [DecidableEq α] (R : List α) (hR : R.Nodup) (e : Nat) (F : List α → Nat)
    (hF : ∀ w, w ∈ words R (2 ^ (e + 1)) → F (rot1 w) = F w) :
    ∃ C, lsum (words R (2 ^ (e + 1))) F = lsum (words R (2 ^ e)) (fun z => F (z ++ z)) + 2 ^ (e + 1) * C := by
  have hW := nodup_words hR (2 ^ (e + 1))
  have hs := lsum_filter_split (sqB (2 ^ e)) F (words R (2 ^ (e + 1)))

  have hsq : lsum ((words R (2 ^ (e + 1))).filter (sqB (2 ^ e))) F
      = lsum (words R (2 ^ e)) (fun z => F (z ++ z)) := by
    rw [lsum_filter, pow2_succ, lsum_words_add]
    refine lsum_congr _ (fun x hx => ?_)
    have hxl := length_of_words hx
    rw [lsum_congr (words R (2 ^ e)) (g := fun y => ind (decide (y = x)) * F (x ++ y)) (fun y _ => by
      rw [← hxl, sqB_app])]
    exact lsum_point (fun y => F (x ++ y)) x _ (nodup_words hR _) hx

  let X := (words R (2 ^ (e + 1))).filter (fun w => !sqB (2 ^ e) w)
  have hXw : ∀ w, w ∈ X → w ∈ words R (2 ^ (e + 1)) ∧ sqB (2 ^ e) w = false := fun w hw => by
    have h := mem_filter_iff.1 hw
    refine ⟨h.1, ?_⟩
    cases bool_cases (sqB (2 ^ e) w) with
    | inl h' => have h2 : (!sqB (2 ^ e) w) = true := h.2; rw [h'] at h2; exact absurd h2 (fun e => Bool.noConfusion e)
    | inr h' => exact h'

  have halves : ∀ w, w ∈ words R (2 ^ (e + 1)) →
      ∃ x y, x.length = 2 ^ e ∧ y.length = 2 ^ e ∧ w = x ++ y := fun w hw => by
    have hl := length_of_words hw
    rw [pow2_succ] at hl
    have hle : 2 ^ e ≤ w.length := by rw [hl]; lin [2 ^ e]
    have h1 := length_take (2 ^ e) w hle
    have h2 : (dropL (2 ^ e) w).length = 2 ^ e := by
      have h3 := congrArg List.length (take_drop (2 ^ e) w)
      rw [length_append, h1, hl] at h3
      exact add_left_cancel h3
    exact ⟨_, _, h1, h2, (take_drop (2 ^ e) w).symm⟩
  have hsqiff : ∀ w, w ∈ words R (2 ^ (e + 1)) → sqB (2 ^ e) w = false → ∀ z, w ≠ z ++ z := by
    intro w hw hf z hz
    have ⟨x, y, hx, hy, hxy⟩ := halves w hw
    rw [hxy] at hz
    have hzl : z.length = 2 ^ e := by
      have h3 := congrArg List.length hz
      rw [length_append, length_append, hx, hy] at h3
      have h4 : 2 ^ e + 2 ^ e = z.length + z.length := h3
      exact (double_inj h4).symm
    have h5 := append_inj' (by rw [hx, hzl]) hz
    rw [hxy, ← hx, sqB_app, h5.1, h5.2, decide_eq_true rfl] at hf
    exact Bool.noConfusion hf
  have hdiv : Dv (2 ^ (e + 1)) (lsum X F) := by
    refine free_div rot1 e F X.length X (Nat.le_refl _) (nodup_filter _ hW) ?_ ?_ ?_ ?_
    · intro w hw
      have h := hXw w hw
      refine mem_filter_iff.2 ⟨rot1_words h.1, ?_⟩
      cases bool_cases (sqB (2 ^ e) (rot1 w)) with
      | inr h' => rw [h']; rfl
      | inl h' =>
        exfalso
        have hr := rot1_words h.1
        have ⟨x, y, hx, hy, hxy⟩ := halves _ hr
        rw [hxy, ← hx, sqB_app] at h'
        have hyx := of_decide_eq_true h'

        have hwl := length_of_words h.1
        have hKp := pow2_pos (e + 1)
        have ⟨K', hK'⟩ : ∃ K', 2 ^ (e + 1) = K' + 1 := by
          cases hc : 2 ^ (e + 1) with
          | zero => rw [hc] at hKp; exact absurd hKp (Nat.not_succ_le_zero 0)
          | succ K' => exact ⟨K', rfl⟩
        have hfull := rot_full w
        rw [hwl, hK'] at hfull
        have hfull' : iter rot1 K' (rot1 w) = w := hfull
        rw [hxy, hyx] at hfull'
        have ⟨z', _, ez⟩ := iter_rot_sq K' x
        rw [ez] at hfull'
        exact hsqiff w h.1 h.2 z' hfull'.symm
    · intro w hw
      have h := length_of_words (hXw w hw).1
      have h2 := rot_full w
      rw [h] at h2
      exact h2
    · intro w hw he
      have h := hXw w hw
      have ⟨x, y, hx, hy, hxy⟩ := halves w h.1
      rw [hxy, ← hx, rot_append] at he
      have h5 := append_inj' (by rw [hx, hy]) he
      exact hsqiff w h.1 h.2 x (by rw [hxy, h5.1])
    · intro w hw
      exact hF w (hXw w hw).1
  have ⟨C, hC⟩ := hdiv
  exact ⟨C, by rw [hs, hsq]; show _ + lsum X F = _; rw [hC]⟩

theorem rot_iter [DecidableEq α] (R : List α) (hR : R.Nodup) (e : Nat) :
    ∀ (j : Nat) (F : Nat → List α → Nat),
      (∀ i w, (∀ x, x ∈ w → x ∈ R) → F i (rot1 w) = F i w) →
      (∀ i z, (∀ x, x ∈ z → x ∈ R) → F i (z ++ z) = F (i + 1) z) →
      ∃ C, lsum (words R (2 ^ (e + j))) (F 0) = lsum (words R (2 ^ e)) (F j) + 2 ^ (e + 1) * C
  | 0, _, _, _ => ⟨0, by rw [Nat.mul_zero]; rfl⟩
  | j + 1, F, hrot, hsq => by
    have ⟨C1, h1⟩ := rot_step R hR (e + j) (F 0) (fun w hw => hrot 0 w (letter_of_words hw))
    have ⟨C2, h2⟩ := rot_iter R hR e j (fun i => F (i + 1)) (fun i w hw => hrot (i + 1) w hw)
      (fun i z hz => hsq (i + 1) z hz)
    have e1 : lsum (words R (2 ^ (e + j))) (fun z => F 0 (z ++ z))
        = lsum (words R (2 ^ (e + j))) (F 1) := lsum_congr _ (fun z hz => hsq 0 z (letter_of_words hz))
    refine ⟨C2 + 2 ^ j * C1, ?_⟩
    show lsum (words R (2 ^ (e + j + 1))) (F 0) = _
    rw [h1, e1, h2]
    have e2 : 2 ^ (e + j + 1) = 2 ^ (e + 1) * 2 ^ j := by
      show 2 ^ (e + j) * 2 = 2 ^ e * 2 * 2 ^ j
      rw [pow2_add]
      nring [2 ^ e, 2 ^ j]
    rw [e2]
    nring [lsum (words R (2 ^ e)) (F (j + 1)), 2 ^ (e + 1), C2, 2 ^ j, C1]

end BalancedGrid
