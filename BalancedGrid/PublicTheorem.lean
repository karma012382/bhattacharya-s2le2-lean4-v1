import BalancedGrid.Main

/-!
# BalancedGrid.PublicTheorem: Transparent Definitions and Public Theorem Signatures

This file is designed for direct, independent inspection of all definitions and
main theorem statements without reading auxiliary proof modules.

Every theorem in this file is proved in pure Lean 4 with zero external dependencies
and zero axioms (`#print axioms` reports an empty axiom set, using neither
`propext`, `Classical.choice`, nor `Quot.sound`).

## Summary of Definitions

1. `IsBalancedGrid m n G`: A black/white coloring `G : Nat → Nat → Bool` of a
   `2m × 2n` grid (rows `i < 2m`, columns `j < 2n`) such that every row has
   exactly `n` entries equal to `true` and every column has exactly `m` entries
   equal to `true`.
2. `EnumeratesBalancedGrids m n L`: `L` is a list of grid colorings that contains
   every balanced `2m × 2n` grid coloring up to agreement on `[0, 2m) × [0, 2n)`,
   with no duplicates.
3. `B m n`: The constructive natural-number count of balanced `2m × 2n` grid
   colorings (proved equal to `L.length` for any `L` satisfying
   `EnumeratesBalancedGrids m n L`, and proved to exist for all `m, n`).
4. `s2 n`: Binary digit sum (uniquely characterized by `s 0 = 0`,
   `s (2 * k) = s k`, `s (2 * k + 1) = s k + 1`).
5. `V2 x e`: `∃ q, x = 2 ^ e * (2 * q + 1)`, proved equivalent to
   `2 ^ e ∣ x ∧ ¬ 2 ^ (e + 1) ∣ x`.
-/

namespace BalancedGrid

/-! ## 1. Self-contained grid coloring definitions -/

/-- Count of `true` values among `f 0, ..., f (k - 1)`. -/
def countTrue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countTrue f k + match f k with | true => 1 | false => 0

/-- A `2m × 2n` black/white grid coloring `G : Nat → Nat → Bool` (rows `i < 2m`,
columns `j < 2n`) is balanced when every row has `n` ones and every column has `m` ones. -/
def IsBalancedGrid (m n : Nat) (G : Nat → Nat → Bool) : Prop :=
  (∀ i, i < 2 * m → countTrue (fun j => G i j) (2 * n) = n) ∧
  (∀ j, j < 2 * n → countTrue (fun i => G i j) (2 * m) = m)

/-- Agreement of two grid colorings on all cells `(i, j)` with `i < 2m` and `j < 2n`. -/
def GridEq (m n : Nat) (G G' : Nat → Nat → Bool) : Prop :=
  ∀ i, i < 2 * m → ∀ j, j < 2 * n → G i j = G' i j

/-- `L` enumerates all balanced `2m × 2n` grid colorings without duplicates modulo `GridEq`. -/
def EnumeratesBalancedGrids (m n : Nat) (L : List (Nat → Nat → Bool)) : Prop :=
  (∀ G, G ∈ L → IsBalancedGrid m n G) ∧
  L.Pairwise (fun G G' => ¬ GridEq m n G G') ∧
  (∀ G, IsBalancedGrid m n G → ∃ G', G' ∈ L ∧ GridEq m n G G')

/-! ## 2. Exact characterization of `V2`, `s2`, and `B` -/

/-- `V2 x e` is equivalent to `2 ^ e ∣ x ∧ ¬ 2 ^ (e + 1) ∣ x`. -/
theorem V2_iff_dvd (x e : Nat) : V2 x e ↔ (2 ^ e ∣ x ∧ ¬ 2 ^ (e + 1) ∣ x) := by
  constructor
  · intro h; exact ⟨V2_dvd h, fun k => V2_not_dvd h k⟩
  · intro ⟨⟨c, hc⟩, h2⟩
    have hp := half_par c
    cases Nat.eq_or_lt_of_le (par_le c) with
    | inl p1 => rw [p1] at hp; exact ⟨half c, by rw [hc, ← hp]⟩
    | inr p0 =>
      have p0' : par c = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ p0) (Nat.zero_le _)
      rw [p0', Nat.add_zero] at hp
      refine absurd ⟨half c, ?_⟩ h2
      show x = 2 ^ e * 2 * half c
      rw [BalancedGrid.Base.mul_assoc, ← hp, hc]

/-- Uniqueness of the binary digit sum function from its standard recurrence. -/
theorem s2_unique_aux (s : Nat → Nat) (h0 : s 0 = 0)
    (he : ∀ k, s (2 * k) = s k) (ho : ∀ k, s (2 * k + 1) = s k + 1) :
    ∀ (M n : Nat), n < M → s n = s2 n
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | M + 1, n, h => by
    cases Nat.eq_or_lt_of_le (Nat.zero_le n) with
    | inl e => rw [← e, h0]; rfl
    | inr hp =>
      have hl := half_lt' hp
      have ih := s2_unique_aux s h0 he ho M (half n) (Nat.lt_of_lt_of_le hl (Nat.le_of_succ_le_succ h))
      have hn := half_par n
      cases Nat.eq_or_lt_of_le (par_le n) with
      | inl p1 =>
        rw [p1] at hn
        have e1 : s n = s (2 * half n + 1) := congrArg s hn
        have e2 : s2 n = s2 (2 * half n + 1) := congrArg s2 hn
        rw [e1, e2, ho, s2_double1, ih]
      | inr p0 =>
        have p0' : par n = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ p0) (Nat.zero_le _)
        rw [p0', Nat.add_zero] at hn
        have e1 : s n = s (2 * half n) := congrArg s hn
        have e2 : s2 n = s2 (2 * half n) := congrArg s2 hn
        rw [e1, e2, he, s2_double, ih]

/-- Any function satisfying `s 0 = 0`, `s (2k) = s k`, `s (2k + 1) = s k + 1` equals `s2`. -/
theorem s2_unique (s : Nat → Nat) (h0 : s 0 = 0)
    (he : ∀ k, s (2 * k) = s k) (ho : ∀ k, s (2 * k + 1) = s k + 1) (n : Nat) :
    s n = s2 n :=
  s2_unique_aux s h0 he ho (n + 1) n (Nat.lt_succ_self n)

/-- Explicit unfolded definitional equation for `B m n`. -/
theorem B_eq_unfolded (m n : Nat) :
    B m n =
      ((words (words [false, true] (2 * n)) (2 * m)).filter (fun A =>
        allB (fun c => decide (cntT c = n)) A &&
        allB (fun i => decide (cntT (A.map (fun c => nthB c i)) = m)) (rangeL (2 * n)))).length :=
  rfl

section GridBridge
open BalancedGrid.Base BalancedGrid.Symm

private def encGrid (m n : Nat) (G : Nat → Nat → Bool) : List (List Bool) :=
  tab (fun j => tab (fun i => G i j) (2 * m)) (2 * n)

private theorem countTrue_eq_cntUpto (f : Nat → Bool) : ∀ k, countTrue f k = cntUpto f k
  | 0 => rfl
  | k + 1 => by
    show countTrue f k + _ = cntUpto f k + _
    rw [countTrue_eq_cntUpto f k]
    cases f k <;> rfl

private theorem ent_encGrid {m n : Nat} (G : Nat → Nat → Bool) {i j : Nat}
    (hi : i < 2 * m) (hj : j < 2 * n) :
    ent (encGrid m n G) i j = G i j := by
  show at' false (at' [] (tab (fun j => tab (fun i => G i j) (2 * m)) (2 * n)) j) i = G i j
  rw [at_tab [] _ (2 * n) j hj, at_tab false _ (2 * m) i hi]

private theorem len_encGrid {m n : Nat} (G : Nat → Nat → Bool) :
    (encGrid m n G).length = 2 * n ∧ ∀ c, c ∈ encGrid m n G → c.length = 2 * m := by
  refine ⟨length_tab _ _, fun c hc => ?_⟩
  have ⟨j, hj, e⟩ := mem_at [] _ c hc
  have hj' : j < 2 * n := by
    have h1 : (encGrid m n G).length = 2 * n := length_tab _ _
    rw [h1] at hj; exact hj
  rw [← e]
  show (at' [] (tab (fun j => tab (fun i => G i j) (2 * m)) (2 * n)) j).length = 2 * m
  rw [at_tab [] _ (2 * n) j hj']
  exact length_tab _ _

private theorem isBal_encGrid {m n : Nat} {G : Nat → Nat → Bool} (h : IsBalancedGrid m n G) :
    IsBal n m (encGrid m n G) :=
  ⟨len_encGrid G,
    fun i hi => (cnt_congr (2 * n) (fun _ hj => ent_encGrid G hi hj)).trans
      ((countTrue_eq_cntUpto (fun j => G i j) (2 * n)).symm.trans (h.1 i hi)),
    fun j hj => (cnt_congr (2 * m) (fun _ hi => ent_encGrid G hi hj)).trans
      ((countTrue_eq_cntUpto (fun i => G i j) (2 * m)).symm.trans (h.2 j hj))⟩

private theorem isBalancedGrid_dec {m n : Nat} {A : List (List Bool)} (h : IsBal n m A) :
    IsBalancedGrid m n (fun i j => ent A i j) :=
  ⟨fun i hi => (countTrue_eq_cntUpto _ _).trans (h.2.1 i hi),
   fun j hj => (countTrue_eq_cntUpto _ _).trans (h.2.2 j hj)⟩

private theorem gridEq_iff_enc {m n : Nat} (G G' : Nat → Nat → Bool) :
    GridEq m n G G' ↔ encGrid m n G = encGrid m n G' := by
  constructor
  · intro h
    have h1 := len_encGrid (m := m) (n := n) G
    have h2 := len_encGrid (m := m) (n := n) G'
    refine ext_at [] _ _ (h1.1.trans h2.1.symm) (fun j hj => ?_)
    have hj2 : j < 2 * n := by rw [← h1.1]; exact hj
    have hc1 := h1.2 _ (at_mem [] _ j hj)
    have hc2 := h2.2 _ (at_mem [] (encGrid m n G') j (by rw [h2.1]; exact hj2))
    refine ext_at false _ _ (hc1.trans hc2.symm) (fun i hi => ?_)
    have hi2 : i < 2 * m := by rw [← hc1]; exact hi
    exact (ent_encGrid G hi2 hj2).trans ((h i hi2 j hj2).trans (ent_encGrid G' hi2 hj2).symm)
  · intro e i hi j hj
    rw [← ent_encGrid G hi hj, ← ent_encGrid G' hi hj, e]

private theorem nodup_map_enc {m n : Nat} : ∀ {L : List (Nat → Nat → Bool)},
    L.Pairwise (fun G G' => ¬ GridEq m n G G') → (L.map (encGrid m n)).Nodup
  | [], _ => List.Pairwise.nil
  | G :: L, h => by
    cases h with
    | cons h1 h2 =>
      refine List.Pairwise.cons (fun A hA e => ?_) (nodup_map_enc h2)
      have ⟨G', hG', e'⟩ := mem_map_iff.1 hA
      exact h1 G' hG' ((gridEq_iff_enc G G').2 (e.trans e'.symm))

/-- Any duplicate-free complete enumeration of balanced `2m × 2n` grids has length `B m n`. -/
theorem balanced_grid_count_eq_B {m n : Nat} {L : List (Nat → Nat → Bool)}
    (hL : EnumeratesBalancedGrids m n L) : L.length = B m n := by
  have key := b1_count n m (L.map (encGrid m n)) (nodup_map_enc hL.2.1) (fun A => by
    constructor
    · intro hA
      have ⟨G, hG, e⟩ := mem_map_iff.1 hA
      rw [← e]; exact isBal_encGrid (hL.1 G hG)
    · intro hA
      have ⟨G', hG', e⟩ := hL.2.2 _ (isBalancedGrid_dec hA)
      refine mem_map_iff.2 ⟨G', hG', ?_⟩
      rw [← (gridEq_iff_enc _ _).1 e]
      exact ext_ent (isBal_encGrid (isBalancedGrid_dec hA)) hA (fun i hi j hj => ent_encGrid _ hi hj))
  rw [B_symm m n, ← key]
  exact (length_map _ _).symm

/-- A complete duplicate-free enumeration of balanced `2m × 2n` grids exists for all `m, n`. -/
theorem exists_balanced_grid_enumeration (m n : Nat) :
    ∃ L : List (Nat → Nat → Bool), EnumeratesBalancedGrids m n L := by
  have key : ∀ l : List (List (List Bool)), l.Nodup → (∀ A, A ∈ l → IsBal n m A) →
      (l.map (fun A i j => ent A i j)).Pairwise (fun G G' => ¬ GridEq m n G G') := by
    intro l
    induction l with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons A l ih =>
      intro hn hb
      cases hn with
      | cons h1 h2 =>
        refine List.Pairwise.cons (fun G hG hs => ?_) (ih h2 (fun C hC => hb C (List.Mem.tail _ hC)))
        have ⟨A', hA', e⟩ := mem_map_iff.1 hG
        rw [← e] at hs
        exact h1 A' hA' (ext_ent (hb A (List.Mem.head _)) (hb A' (List.Mem.tail _ hA')) hs)
  refine ⟨(BL n m).map (fun A i j => ent A i j), ?_, key _ (nodup_BL n m) (fun A hA => (mem_BL n m A).1 hA), ?_⟩
  · intro G hG
    have ⟨A, hA, e⟩ := mem_map_iff.1 hG
    rw [← e]; exact isBalancedGrid_dec ((mem_BL n m A).1 hA)
  · intro G hG
    refine ⟨fun i j => ent (encGrid m n G) i j, mem_map_iff.2 ⟨encGrid m n G, (mem_BL n m _).2 (isBal_encGrid hG), rfl⟩, ?_⟩
    exact fun i hi j hj => (ent_encGrid G hi hj).symm

end GridBridge

/-! ## 3. Definition-independent public theorem statements -/

/-- **Theorem 1 (Two-term family, no gap condition — definition-independent statement).**
For any `b < a`, any `n`, any function `s : Nat → Nat` satisfying the binary digit-sum
recurrence, and any duplicate-free enumeration `L` of all balanced `2(2^a + 2^b) × 2n`
grid colorings:
`2^(2 * s n) ∣ L.length` and `¬ 2^(2 * s n + 1) ∣ L.length`. -/
theorem bhattacharya_two_pow_independent
    (s : Nat → Nat) (h0 : s 0 = 0) (he : ∀ k, s (2 * k) = s k) (ho : ∀ k, s (2 * k + 1) = s k + 1)
    (a b n : Nat) (hab : b < a)
    (L : List (Nat → Nat → Bool)) (hL : EnumeratesBalancedGrids (2 ^ a + 2 ^ b) n L) :
    2 ^ (2 * s n) ∣ L.length ∧ ¬ 2 ^ (2 * s n + 1) ∣ L.length := by
  rw [s2_unique s h0 he ho n, balanced_grid_count_eq_B hL]
  exact bhattacharya_two_pow_dvd a b n hab

/-- **Theorem 2 (Full `s_2 ≤ 2` regime — definition-independent statement).**
For any `m, n`, any function `s : Nat → Nat` satisfying the binary digit-sum recurrence,
and any duplicate-free enumeration `L` of all balanced `2m × 2n` grid colorings:
if `s m ≤ 2 ∨ s n ≤ 2`, then
`2^(s m * s n) ∣ L.length` and `¬ 2^(s m * s n + 1) ∣ L.length`. -/
theorem bhattacharya_s2_le_two_independent
    (s : Nat → Nat) (h0 : s 0 = 0) (he : ∀ k, s (2 * k) = s k) (ho : ∀ k, s (2 * k + 1) = s k + 1)
    (m n : Nat) (L : List (Nat → Nat → Bool)) (hL : EnumeratesBalancedGrids m n L)
    (h : s m ≤ 2 ∨ s n ≤ 2) :
    2 ^ (s m * s n) ∣ L.length ∧ ¬ 2 ^ (s m * s n + 1) ∣ L.length := by
  rw [s2_unique s h0 he ho m, s2_unique s h0 he ho n] at h
  rw [s2_unique s h0 he ho m, s2_unique s h0 he ho n, balanced_grid_count_eq_B hL]
  exact bhattacharya_s2_le_two_dvd m n h

/-! ## 4. Scope boundary checks -/

/-- `(6, 7)` lies inside the proved `s_2 ≤ 2` region, while `(7, 7)` is the minimal
pair outside the `s_2(m) ≤ 2 ∨ s_2(n) ≤ 2` hypothesis. -/
theorem scope_boundary_6_7_vs_7_7 :
    (s2 6 ≤ 2 ∨ s2 7 ≤ 2) ∧ ¬ (s2 7 ≤ 2 ∨ s2 7 ≤ 2) := by decide

/-- Sample values of `s2` confirming standard binary digit sums. -/
theorem s2_samples :
    [s2 0, s2 1, s2 6, s2 7, s2 10, s2 18, s2 24, s2 31] = [0, 1, 2, 3, 2, 2, 2, 5] := by decide

end BalancedGrid
