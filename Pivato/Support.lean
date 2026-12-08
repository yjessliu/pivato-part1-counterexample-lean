import Pivato.Measure

/-!
# Full support

For a word `w` of length `L`:
1. (`exists_m`) there is an integer `m` with `Σ_{i<3L} hel (r i) (m + j) = w j` for `j < L`.  Tori
   `i < L` are left at position `0`; torus `L + t` contributes the unit window `e_t` if needed, and the
   tori `2L, …, 3L-1` the zero window.  Each step moves `m` by a multiple of `N 0 ⋯ N (k-1)`, which does
   not change the earlier tori; this is possible because the window exists in every residue class
   mod `3` and `gcd(N k, N 0 ⋯ N (k-1)) ∣ 3`.
2. (`window_pos`) the cylinder `C = {g_i = m, i < 3L}` of `Ω` is open and nonempty, so has positive
   Haar mass; inside it the tori `i ≥ 3L` are nonzero on the window with mass at most
   `L · 2^{-(3L+4)} · haar C ≤ haar C / 2`; on the rest, `Π(g) = w` on the window.
-/

open MeasureTheory Finset

namespace Pivato

/-- One step: torus `k ≥ L` can be given any pattern that occurs in every residue class mod `3`,
without changing tori `i < k`. -/
lemma step {k L : ℕ} (m n : ℤ) (p : ℕ → ZMod 2) (hn : n ≡ m [ZMOD 3])
    (hp : ∀ j < L, hel (r k) (n + j) = p j) :
    ∃ m' : ℤ, ∀ j < L, ∑ i ∈ range (k + 1), hel (r i) (m' + j)
      = ∑ i ∈ range k, hel (r i) (m + j) + p j := by
  have hd : ((Nat.gcd (P k) (N k) : ℕ) : ℤ) ∣ n - m := by
    have h3 : (3 : ℤ) ∣ n - m := Int.ModEq.dvd hn.symm
    have : Nat.gcd (P k) (N k) ∣ 3 := by rw [Nat.gcd_comm]; exact gcd_N_P le_rfl
    exact (Int.natCast_dvd_natCast.2 this).trans h3
  obtain ⟨t, ht⟩ := hd
  have hb := Int.gcd_eq_gcd_ab (P k : ℤ) (N k : ℤ)
  rw [Int.gcd_natCast_natCast] at hb
  refine ⟨m + (P k : ℤ) * (Int.gcdA (P k) (N k) * t), fun j hj => ?_⟩
  rw [sum_range_succ, ← hp j hj]
  congr 1
  · refine sum_congr rfl fun i hi => hel_congr (r_pos i) ?_
    have hdiv : ((N i : ℕ) : ℤ) ∣ (P k : ℤ) := Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ hi)
    show _ ≡ _ [ZMOD ((N i : ℕ) : ℤ)]
    rw [Int.modEq_iff_dvd]
    have : m + (j : ℤ) - (m + (P k : ℤ) * (Int.gcdA (P k) (N k) * t) + j)
        = -((P k : ℤ) * (Int.gcdA (P k) (N k) * t)) := by ring
    rw [this]
    exact (hdiv.mul_right _).neg_right
  · apply hel_congr (r_pos k)
    show _ ≡ _ [ZMOD ((N k : ℕ) : ℤ)]
    rw [Int.modEq_iff_dvd]
    exact ⟨Int.gcdB (P k) (N k) * t, by linear_combination ht + t * hb⟩

/-- Torus `k ≥ L` realises the pattern "`v` at slot `t`, `0` elsewhere" in every residue class. -/
lemma torus_pattern {k L : ℕ} (hk : L ≤ k) (m : ℤ) {t : ℕ} (ht : t < L) (v : ZMod 2) :
    ∃ n : ℤ, n ≡ m [ZMOD 3] ∧ ∀ j < L, hel (r k) (n + j) = if j = t then v else 0 := by
  have hr : L + 17 ≤ r k := by have := r_ge k; omega
  have hpow : ∀ a, a ≤ r k → 2 ^ a ≤ 2 ^ r k := fun a ha => Nat.pow_le_pow_right (by norm_num) ha
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v with hv | hv <;> subst hv
  · obtain ⟨n, hn, hw⟩ := hel_zero (e := r k) (L := L) (r_pos k)
      (by have := @Nat.lt_two_pow_self (L + 4); have := hpow (L + 4) (by omega); omega) m
    exact ⟨n, hn, fun j hj => by rw [hw j hj]; simp⟩
  · have h1 : L ≤ 2 ^ L := (@Nat.lt_two_pow_self L).le
    have h2 : 2 ^ (L + 1) + L + 1 ≤ 2 ^ r k := by
      have := @Nat.lt_two_pow_self (L + 1)
      have := hpow (L + 2) (by omega)
      rw [pow_succ 2 (L + 1)] at this; omega
    exact hel_unit (r_pos k) h1 h2 ht m

lemma phase1 (L : ℕ) (u : ℕ → ZMod 2) : ∀ t ≤ L, ∃ m : ℤ, ∀ j < L,
    ∑ i ∈ range (L + t), hel (r i) (m + j) =
      ∑ i ∈ range L, hel (r i) (j : ℤ) + (if j < t then u j else 0) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨0, fun j _ => by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨m, hm⟩ := ih (by omega)
    obtain ⟨n, hn, hw⟩ := torus_pattern (k := L + t) (L := L) (by omega) m (t := t) (by omega) (u t)
    obtain ⟨m', hm'⟩ := step m n _ hn hw
    refine ⟨m', fun j hj => ?_⟩
    rw [← add_assoc, hm' j hj, hm j hj, add_assoc]
    congr 1
    by_cases h1 : j < t
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
    · by_cases h2 : j = t
      · subst h2; rw [if_neg h1, if_pos rfl, if_pos (by omega), zero_add]
      · rw [if_neg h1, if_neg h2, if_neg (by omega), add_zero]

lemma phase2 (L : ℕ) (hL : 1 ≤ L) (w : ℕ → ZMod 2) : ∀ s, ∃ m : ℤ, ∀ j < L,
    ∑ i ∈ range (L + L + s), hel (r i) (m + j) = w j := by
  intro s
  induction s with
  | zero =>
    obtain ⟨m, hm⟩ := phase1 L (fun j => w j - ∑ i ∈ range L, hel (r i) (j : ℤ)) L le_rfl
    refine ⟨m, fun j hj => ?_⟩
    rw [add_zero, hm j hj, if_pos hj]; ring
  | succ s ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn, hw⟩ := torus_pattern (k := L + L + s) (L := L) (by omega) m (t := 0) hL 0
    obtain ⟨m', hm'⟩ := step m n _ hn hw
    refine ⟨m', fun j hj => ?_⟩
    rw [← add_assoc, hm' j hj, hm j hj]; simp

lemma exists_m (L : ℕ) (hL : 1 ≤ L) (w : ℕ → ZMod 2) : ∃ m : ℤ, ∀ j < L,
    ∑ i ∈ range (3 * L), hel (r i) (m + j) = w j := by
  obtain ⟨m, hm⟩ := phase2 L hL w L
  exact ⟨m, fun j hj => by rw [show 3 * L = L + L + L by ring]; exact hm j hj⟩

lemma measurableSet_window (L : ℕ) (w : ℕ → ZMod 2) :
    MeasurableSet {g : Ω | ∀ j < L, Pi_ g j = w j} := by
  have : {g : Ω | ∀ j < L, Pi_ g j = w j} = ⋂ j, ⋂ (_ : j < L), {g | Pi_ g j = w j} := by
    ext g; simp
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_Pi_apply _) measurable_const

/-- Every row word of length `L` at positions `0, …, L-1` has positive mass. -/
theorem window_pos (L : ℕ) (w : ℕ → ZMod 2) : 0 < haar {g : Ω | ∀ j < L, Pi_ g j = w j} := by
  rcases Nat.eq_zero_or_pos L with hL0 | hL
  · subst hL0; simp
  set K := 3 * L
  obtain ⟨m, hm⟩ := exists_m L hL w
  set C : Set Ω := ⋂ i ∈ range K, (fun g : Ω => g.1 i) ⁻¹' {(m : ZMod (N i))}
  have hmemC : ∀ g, g ∈ C ↔ ∀ i < K, g.1 i = (m : ZMod (N i)) := by
    intro g; simp [C]
  have hCo : IsOpen C :=
    isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_coord i)
  have hCpos : 0 < haar C := hCo.measure_pos haar ⟨intΩ m, (hmemC _).2 fun i _ => by simp⟩
  have hCi : ∀ (n : ℤ) (g : Ω), intΩ (n * P K) + g ∈ C ↔ g ∈ C := by
    intro n g
    rw [hmemC, hmemC]
    refine forall₂_congr fun i hi => ?_
    have h0 : ((n * (P K : ℤ) : ℤ) : ZMod (N i)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
        (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ (mem_range.2 hi))) _)
    simp only [AddSubgroup.coe_add, Pi.add_apply, intΩ_apply, h0, zero_add]
  set bad : Set Ω := ⋃ j ∈ range L, ⋃ i, {g | y (K + i) g j ≠ 0}
  have hbad : MeasurableSet bad :=
    Finset.measurableSet_biUnion _ fun j _ => MeasurableSet.iUnion fun i =>
      (measurableSet_eq_fun (measurable_y _ _) measurable_const).compl
  have hbound : haar (C ∩ bad) ≤ 2⁻¹ * haar C := by
    calc haar (C ∩ bad) ≤ haar (⋃ j ∈ range L, ⋃ i, C ∩ {g | y (K + i) g j ≠ 0}) := by
          refine measure_mono fun g hg => ?_
          simp only [bad, Set.mem_inter_iff, Set.mem_iUnion] at hg ⊢
          obtain ⟨hC, j, hj, i, hi⟩ := hg
          exact ⟨j, hj, i, hC, hi⟩
      _ ≤ ∑ j ∈ range L, haar (⋃ i, C ∩ {g | y (K + i) g j ≠ 0}) := measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ range L, ∑' i, haar (C ∩ {g | y (K + i) g j ≠ 0}) :=
          sum_le_sum fun j _ => measure_iUnion_le _
      _ ≤ ∑ j ∈ range L, ∑' i, dens (K + i) * haar C :=
          sum_le_sum fun j _ => ENNReal.tsum_le_tsum fun i =>
            bound_y_ne_zero (by omega) hCo.measurableSet hCi j
      _ = (L : ENNReal) * ((2⁻¹ : ENNReal) ^ (K + 3) * 2⁻¹) * haar C := by
          rw [sum_congr rfl fun j _ => ENNReal.tsum_mul_right, tsum_dens_shift, sum_const,
            card_range, nsmul_eq_mul, ← pow_succ]; ring
      _ ≤ 1 * 2⁻¹ * haar C := by
          rw [← mul_assoc]
          gcongr
          have hL2 : (L : ENNReal) ≤ 2 ^ (K + 3) := by
            have := @Nat.lt_two_pow_self L
            have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show L ≤ K + 3 by omega)
            exact_mod_cast (show L ≤ 2 ^ (K + 3) by omega)
          calc (L : ENNReal) * (2⁻¹ : ENNReal) ^ (K + 3) ≤ 2 ^ (K + 3) * (2⁻¹) ^ (K + 3) := by
                gcongr
            _ = 1 := by
                rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
      _ = 2⁻¹ * haar C := by rw [one_mul]
  have hdiff : 0 < haar (C \ bad) := by
    rw [pos_iff_ne_zero]
    intro h0
    have h1 := measure_inter_add_sdiff (μ := haar) C hbad
    rw [h0, add_zero] at h1
    have h2 : haar C / 2 < haar C := ENNReal.half_lt_self hCpos.ne' (measure_ne_top _ _)
    rw [ENNReal.div_eq_inv_mul] at h2
    rw [h1] at hbound
    exact absurd hbound (not_le.2 h2)
  refine lt_of_lt_of_le hdiff (measure_mono fun g hg => ?_)
  obtain ⟨hgC, hgb⟩ := hg
  rw [hmemC] at hgC
  intro j hj
  have hzero : ∀ i, K ≤ i → y i g j = 0 := by
    intro i hi
    by_contra hne
    apply hgb
    simp only [bad, Set.mem_iUnion]
    exact ⟨j, mem_range.2 hj, i - K, by rw [Nat.add_sub_cancel' hi]; exact hne⟩
  rw [Pi_eq_sum g j K hzero, ← hm j hj]
  refine sum_congr rfl fun i hi => ?_
  rw [y, hgC i (mem_range.1 hi), ← fi_intCast]
  push_cast; rfl

/-- **Full support** of `η`. -/
theorem eta_fullSupport : HasFullSupport eta := by
  intro S c
  set B : ℕ := ∑ z ∈ S, z.natAbs
  set L := 2 * B + 1
  have hS : ∀ z ∈ S, z.natAbs ≤ B := fun z hz =>
    single_le_sum (f := fun z : ℤ => z.natAbs) (fun _ _ => Nat.zero_le _) hz
  set W := {g : Ω | ∀ j < L, Pi_ g j = c ((j : ℤ) - B)}
  have hsub : (intΩ (-(B : ℤ)) + ·) ⁻¹' W ⊆ Pi_ ⁻¹' cylinder S c := by
    intro g hg z hz
    simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, Pi_add_int] at hg
    have hzB := hS z hz
    have := hg (z + B).toNat (by omega)
    rw [show ((z + B).toNat : ℤ) + -(B : ℤ) = z by omega,
      show ((z + B).toNat : ℤ) - (B : ℤ) = z by omega] at this
    exact this
  rw [eta, Measure.map_apply measurable_Pi]
  · calc 0 < haar W := window_pos L _
      _ = haar ((intΩ (-(B : ℤ)) + ·) ⁻¹' W) := (haar_preimage_add _ (measurableSet_window L _)).symm
      _ ≤ _ := measure_mono hsub
  · have : cylinder S c = ⋂ z ∈ S, {a : ℤ → ZMod 2 | a z = c z} := by ext a; simp [cylinder]
    rw [this]
    exact Finset.measurableSet_biInter _ fun z _ =>
      measurableSet_eq_fun (measurable_pi_apply z) measurable_const

end Pivato
