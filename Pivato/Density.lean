import Pivato.Helix

/-!
# Density of the helical sequence

At most `3^e` of the `4^e - 1` residues carry a `1` (`card_helZ_ne_zero`).  Write `n = a + q c`
with `a, c < q`.  Then `s^n = s^a (s+1)^c = Σ_k C(c,k) s^{a+k}`, and `ℓ(s^{a+k}) ≠ 0` forces
`a + k ∈ {0, q}`, so `a ↦ (q - a) mod q` maps the ones of block `c` injectively into the odd
entries of row `c` of Pascal's triangle.  Row `2^j + c` has at most twice as many odd entries as
row `c` (Frobenius), which gives `3^e` odd entries in rows `0, …, 2^e - 1` (no Lucas theorem).
-/

open Polynomial Finset

namespace Pivato

/-- Number of nonzero coefficients of `p` below `B`. -/
noncomputable def cnt (B : ℕ) (p : (ZMod 2)[X]) : ℕ :=
  ((range B).filter (fun k => p.coeff k ≠ 0)).card

lemma cnt_double (B m : ℕ) (p : (ZMod 2)[X]) : cnt B (p * X ^ m + p) ≤ 2 * cnt B p := by
  unfold cnt
  set S := (range B).filter (fun k => p.coeff k ≠ 0)
  calc ((range B).filter (fun k => (p * X ^ m + p : (ZMod 2)[X]).coeff k ≠ (0 : ZMod 2))).card
      ≤ (S ∪ S.image (· + m)).card := by
        refine card_le_card fun k hk => ?_
        simp only [S, mem_filter, mem_range, coeff_add, coeff_mul_X_pow'] at hk
        simp only [S, mem_union, mem_filter, mem_range, mem_image]
        by_cases h : p.coeff k = 0
        · right
          rw [h, add_zero] at hk
          by_cases hm : m ≤ k
          · rw [if_pos hm] at hk
            exact ⟨k - m, ⟨by omega, hk.2⟩, by omega⟩
          · rw [if_neg hm] at hk; exact absurd rfl hk.2
        · left; exact ⟨hk.1, h⟩
    _ ≤ S.card + (S.image (· + m)).card := card_union_le _ _
    _ ≤ 2 * S.card := by have := card_image_le (s := S) (f := (· + m)); omega

lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

lemma cnt_row_double (B j c : ℕ) : cnt B ((X + 1) ^ (2 ^ j + c)) ≤ 2 * cnt B ((X + 1) ^ c) := by
  have : (X + 1 : (ZMod 2)[X]) ^ (2 ^ j + c) = (X + 1) ^ c * X ^ (2 ^ j) + (X + 1) ^ c := by
    rw [pow_add, add_pow_two_pow two_eq_zero_poly, one_pow]; ring
  rw [this]; exact cnt_double _ _ _

lemma sum_cnt_row (B j : ℕ) : ∑ c ∈ range (2 ^ j), cnt B ((X + 1) ^ c) ≤ 3 ^ j := by
  induction j with
  | zero =>
    simp only [pow_zero, range_one, sum_singleton, cnt]
    refine (card_le_card (t := {0}) fun k hk => ?_).trans (by simp)
    simp only [mem_filter, coeff_one] at hk
    simp only [mem_singleton]
    by_contra h; exact hk.2 (if_neg h)
  | succ j ih =>
    rw [pow_succ, mul_two, sum_range_add, pow_succ]
    have : ∑ c ∈ range (2 ^ j), cnt B ((X + 1) ^ (2 ^ j + c))
        ≤ ∑ c ∈ range (2 ^ j), 2 * cnt B ((X + 1) ^ c) :=
      sum_le_sum fun c _ => cnt_row_double B j c
    rw [← mul_sum] at this
    omega

/-- Counting a predicate on `[0, q C)` block by block. -/
lemma card_filter_range_mul (p : ℕ → Prop) [DecidablePred p] (q C : ℕ) :
    ((range (q * C)).filter p).card = ∑ c ∈ range C, ((range q).filter (fun a => p (a + q * c))).card := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [mul_add, mul_one, card_filter, sum_range_add, ← card_filter, ih, sum_range_succ]
    congr 1
    rw [card_filter]
    exact sum_congr rfl fun a _ => by rw [add_comm (q * C) a]

variable {e : ℕ}

lemma ell_ne_zero_cases (he : 1 ≤ e) {n : ℕ} (hn : n + 2 ≤ 2 * 2 ^ e)
    (h : ell e (sg e ^ n) ≠ 0) : n = 0 ∨ n = 2 ^ e := by
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hc.2 with h1 | h1
  · exact h (ell_sg_pow_mid he (by omega) h1)
  · have : n = 2 ^ e + (n - 2 ^ e) := by omega
    rw [this] at h
    exact h (ell_sg_pow_upper he (by omega) (by omega))

lemma ell_block (he : 1 ≤ e) (a c : ℕ) :
    ell e (sg e ^ (a + 2 ^ e * c)) =
      ∑ k ∈ range (c + 1), (c.choose k) • ell e (sg e ^ (a + k)) := by
  rw [pow_add, pow_mul, sg_pow_q, add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← nsmul_eq_mul', mul_smul_comm, map_nsmul, ← pow_add]

lemma card_block_le (he : 1 ≤ e) {c : ℕ} (hc : c < 2 ^ e) :
    ((range (2 ^ e)).filter (fun a => ell e (sg e ^ (a + 2 ^ e * c)) ≠ 0)).card
      ≤ cnt (2 ^ e) ((X + 1) ^ c) := by
  unfold cnt
  refine card_le_card_of_injOn (fun a => (2 ^ e - a) % 2 ^ e) ?_ ?_
  · intro a ha
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    rw [ell_block he] at ha2
    obtain ⟨k, hk, hk2⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha2
    simp only [mem_range] at hk
    have hch : ((c.choose k : ℕ) : ZMod 2) ≠ 0 := by
      intro h0; apply hk2; rw [nsmul_eq_mul, h0, zero_mul]
    have hell : ell e (sg e ^ (a + k)) ≠ 0 := by
      intro h0; apply hk2; rw [h0, smul_zero]
    have hcase := ell_ne_zero_cases he (by omega) hell
    have hka : (2 ^ e - a) % 2 ^ e = k := by
      rcases hcase with h0 | h0
      · have ha0 : a = 0 := by omega
        have hk0 : k = 0 := by omega
        subst ha0 hk0; simp
      · have : 2 ^ e - a < 2 ^ e := by omega
        rw [Nat.mod_eq_of_lt this]; omega
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos e), ?_⟩
    rw [hka, coeff_X_add_one_pow]; exact hch
  · intro a ha b hb hab
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb hab
    have h1 := ha.1; have h2 := hb.1
    rcases Nat.eq_zero_or_pos a with h | h <;> rcases Nat.eq_zero_or_pos b with h' | h'
    · omega
    · subst h; rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · subst h'; rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega

lemma card_ell_ne_zero (he : 1 ≤ e) :
    ((range (2 ^ e * 2 ^ e)).filter (fun n => ell e (sg e ^ n) ≠ 0)).card ≤ 3 ^ e := by
  rw [card_filter_range_mul]
  calc ∑ c ∈ range (2 ^ e), ((range (2 ^ e)).filter (fun a => ell e (sg e ^ (a + 2 ^ e * c)) ≠ 0)).card
      ≤ ∑ c ∈ range (2 ^ e), cnt (2 ^ e) ((X + 1) ^ c) :=
        sum_le_sum fun c hc => card_block_le he (by simpa using hc)
    _ ≤ 3 ^ e := sum_cnt_row _ _

/-- **Density bound**: at most `3^e` residues mod `4^e - 1` carry a `1`. -/
lemma card_helZ_ne_zero (he : 1 ≤ e) [NeZero (4 ^ e - 1)] :
    (univ.filter (fun b : ZMod (4 ^ e - 1) => helZ e b ≠ 0)).card ≤ 3 ^ e := by
  have h4 : 4 ^ e = 2 ^ e * 2 ^ e := by rw [← mul_pow]; norm_num
  refine le_trans ?_ (card_ell_ne_zero he)
  refine card_le_card_of_injOn (fun b => b.val) ?_ (fun a _ b _ h => ZMod.val_injective _ h)
  intro b hb
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_range] at hb ⊢
  refine ⟨?_, ?_⟩
  · have := ZMod.val_lt b; rw [← h4]; omega
  · rw [helZ, hel_nat he] at hb; exact hb

end Pivato
