import BalancedGrid.Defs

/-!
# BalancedGrid.Norm: First-column normalization `B (M + 1) n = choose (2 * n) n * D (M + 1) n` (axiom-free).
-/

namespace BalancedGrid
open BalancedGrid.Base

def Dr (n M L : Nat) (r : List Bool) : Nat :=
  lsum (words (cols n) L) (fun w => ind (decide (kap (2 * n) (r :: w) = rep (2 * n) M)))

theorem B_split (M n : Nat) : B (M + 1) n = lsum (cols n) (Dr n (M + 1) (2 * M + 1)) := by
  rw [B_eq_lsum]
  show lsum (words (cols n) (2 * M + 1 + 1)) _ = _
  rw [lsum_words_succ]
  rfl

theorem D_eq (M n : Nat) : D (M + 1) n = Dr n (M + 1) (2 * M + 1) (r0 n) := by
  unfold D
  show lsum (words (cols n) (2 * M + 1 + 1)) _ = _
  rw [lsum_words_succ]
  rw [lsum_congr (cols n) (g := fun r => ind (decide (r = r0 n)) * Dr n (M + 1) (2 * M + 1) r) (fun r _ => by
    unfold Dr
    rw [← lsum_mul]
    refine lsum_congr _ (fun w _ => ?_)
    show ind (decide (r = r0 n) && decide (kap (2 * n) (r :: w) = rep (2 * n) (M + 1))) = _
    rw [ind_and])]
  exact lsum_point _ (r0 n) (cols n) (nodup_cols n) (r0_mem n)

theorem Dr_const (n M L : Nat) (r : List Bool) (hr : r ∈ cols n) : Dr n M L r = Dr n M L (r0 n) := by
  have hr2 := mem_cols.1 hr
  have hN : r.length = 2 * n := hr2.1
  have hcN : cntN r = n := by
    have h := cnt_TN r
    rw [hr2.2, hN, Nat.two_mul] at h
    exact add_left_cancel h
  have hφr : arr r r = r0 n := by rw [arr_self, hr2.2, hcN]; rfl
  have hmap : ∀ c, c ∈ cols n → arr r c ∈ cols n := fun c hc => by
    have h := mem_cols.1 hc
    exact mem_cols.2 ⟨by rw [length_arr r c (by rw [h.1, hN]), h.1],
      by rw [cntT_arr' r c (by rw [h.1, hN]), h.2]⟩
  have hinj : ∀ c, c ∈ cols n → ∀ c', c' ∈ cols n → arr r c = arr r c' → c = c' :=
    fun c hc c' hc' e => arr_inj r c c' (by rw [(mem_cols.1 hc).1, hN]) (by rw [(mem_cols.1 hc').1, hN]) e
  unfold Dr
  rw [lsum_congr (words (cols n) L)
    (g := fun w => ind (decide (kap (2 * n) (r0 n :: w.map (arr r)) = rep (2 * n) M))) (fun w hw => by
      have hA : ColsLen r.length (r :: w) := fun c hc => by
        rw [hN]
        cases hc with
        | head => exact hN
        | tail _ hc => exact colsLen_of_words hw c hc
      have key := kap_arr r (r :: w) hA
      have hrep := arr_rep M r
      rw [hN] at key hrep
      have hmapA : (r :: w).map (arr r) = r0 n :: w.map (arr r) := by
        show arr r r :: w.map (arr r) = _
        rw [hφr]
      rw [hmapA] at key
      rw [key]
      exact Decidable.byCases (p := kap (2 * n) (r :: w) = rep (2 * n) M)
        (fun e => by rw [ind_dec_true e, ind_dec_true (by rw [e, hrep])])
        (fun ne => by
          rw [ind_dec_false ne, ind_dec_false (fun e => ne (arr_inj r _ _
            (by rw [length_kap (2 * n) (r :: w) (by rw [← hN]; exact hA), hN])
            (by rw [length_rep, hN]) (by rw [e, hrep])))]))]
  exact lsum_words_map (cols n) (nodup_cols n) (arr r) hmap hinj L
    (fun w => ind (decide (kap (2 * n) (r0 n :: w) = rep (2 * n) M)))

theorem B_norm (M n : Nat) : B (M + 1) n = choose (2 * n) n * D (M + 1) n := by
  rw [B_split, D_eq, lsum_congr (cols n) (g := fun _ => Dr n (M + 1) (2 * M + 1) (r0 n))
    (fun r hr => Dr_const n (M + 1) (2 * M + 1) r hr), lsum_const, length_cols]

end BalancedGrid
