import Pivato.Omega
import Pivato.Density

/-!
# The measure `η`

* `fi i = helZ (r i)` on `ZMod (N i)`; torus `i` read at site `n` and position `g`:
  `y i g n = fi i (g_i + n)`;
* `Π g n = Σᶠ_i y i g n` (a `finsum`: `0` where infinitely many terms are nonzero), `η = Π_* haar`;
* `Π (k·one + g) = Π g (· + k)` everywhere, `Π (Q + g) = F (Π g)` when the sum is locally finite,
  which holds almost surely (Borel–Cantelli, using the density bound).
-/

open MeasureTheory Finset Filter

namespace Pivato

lemma r_pos (i : ℕ) : 1 ≤ r i := by have := r_ge i; omega

/-- Torus `i` as a function on `ZMod (N i)`. -/
noncomputable def fi (i : ℕ) (b : ZMod (N i)) : ZMod 2 := helZ (r i) b

lemma fi_intCast (i : ℕ) (n : ℤ) : fi i (n : ZMod (N i)) = hel (r i) n :=
  helZ_intCast (r_pos i) n

lemma fi_eq_hel (i : ℕ) (b : ZMod (N i)) : fi i b = hel (r i) (b.val : ℤ) := rfl

lemma fi_rec (i : ℕ) (b : ZMod (N i)) : fi i (b + q i) = fi i b + fi i (b + 1) := by
  have hb : b = (((b.val : ℕ) : ℤ) : ZMod (N i)) := by simp
  rw [hb]
  have e1 : ((((b.val : ℕ) : ℤ) : ZMod (N i)) + (q i : ZMod (N i)))
      = ((((b.val : ℕ) : ℤ) + ((2 ^ r i : ℕ) : ℤ) : ℤ) : ZMod (N i)) := by push_cast; simp [q]
  have e2 : ((((b.val : ℕ) : ℤ) : ZMod (N i)) + 1) = ((((b.val : ℕ) : ℤ) + 1 : ℤ) : ZMod (N i)) := by
    push_cast; rfl
  rw [e1, e2, fi_intCast, fi_intCast, fi_intCast, hel_rec (r_pos i)]

/-- The `i`-th translated torus, read at site `n`. -/
noncomputable def y (i : ℕ) (g : Ω) (n : ℤ) : ZMod 2 := fi i (g.1 i + (n : ZMod (N i)))

/-- The summation map. -/
noncomputable def Pi_ (g : Ω) : ℤ → ZMod 2 := fun n => ∑ᶠ i, y i g n

/-- **The measure** `η`. -/
noncomputable def eta : Measure (ℤ → ZMod 2) := haar.map Pi_

lemma measurable_y (i : ℕ) (n : ℤ) : Measurable (fun g : Ω => y i g n) :=
  (measurable_of_countable (fun b : ZMod (N i) => fi i (b + (n : ZMod (N i))))).comp
    (measurable_coord i)

lemma y_add_int (i : ℕ) (k : ℤ) (g : Ω) (n : ℤ) : y i (intΩ k + g) n = y i g (n + k) := by
  simp only [y, AddSubgroup.coe_add, Pi.add_apply, intΩ_apply]
  push_cast; ring_nf

lemma Pi_add_int (k : ℤ) (g : Ω) : Pi_ (intΩ k + g) = fun n => Pi_ g (n + k) := by
  funext n; simp only [Pi_, y_add_int]

lemma y_add_Q (i : ℕ) (g : Ω) (n : ℤ) : y i (QΩ + g) n = y i g n + y i g (n + 1) := by
  simp only [y, AddSubgroup.coe_add, Pi.add_apply, QΩ_apply]
  rw [show (q i : ZMod (N i)) + g.1 i + (n : ZMod (N i)) = (g.1 i + (n : ZMod (N i))) + q i by ring,
    fi_rec]
  push_cast; ring_nf

/-! ## Local finiteness -/

/-- At every site only finitely many tori are nonzero. -/
def LocFin (g : Ω) : Prop := ∀ n : ℤ, ∃ K, ∀ i, K ≤ i → y i g n = 0

lemma Pi_eq_sum (g : Ω) (n : ℤ) (K : ℕ) (h : ∀ i, K ≤ i → y i g n = 0) :
    Pi_ g n = ∑ i ∈ range K, y i g n := by
  unfold Pi_
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  simp only [Function.mem_support, coe_range, Set.mem_Iio] at hi ⊢
  by_contra hc
  exact hi (h i (by omega))

lemma Pi_eq_zero (g : Ω) (n : ℤ) (h : ¬ ∃ K, ∀ i, y (K + i) g n = 0) : Pi_ g n = 0 := by
  unfold Pi_
  refine finsum_of_infinite_support ?_
  intro hfin
  obtain ⟨K, hK⟩ := hfin.bddAbove
  apply h
  refine ⟨K + 1, fun i => ?_⟩
  by_contra hc
  have := hK (show K + 1 + i ∈ Function.support (fun i => y i g n) from hc)
  omega

lemma measurable_Pi_apply (n : ℤ) : Measurable (fun g => Pi_ g n) := by
  refine measurable_to_countable' fun c => ?_
  have hset : (fun g => Pi_ g n) ⁻¹' {c} =
      {g | (∃ K, (∀ i, y (K + i) g n = 0) ∧ ∑ i ∈ range K, y i g n = c) ∨
        ((¬ ∃ K, ∀ i, y (K + i) g n = 0) ∧ (0 : ZMod 2) = c)} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    by_cases h : ∃ K, ∀ i, y (K + i) g n = 0
    · obtain ⟨K, hK⟩ := h
      have hF : Pi_ g n = ∑ i ∈ range K, y i g n := Pi_eq_sum g n K (fun i hi => by
        have := hK (i - K); rwa [Nat.add_sub_cancel' hi] at this)
      constructor
      · intro hc; exact Or.inl ⟨K, hK, hF ▸ hc⟩
      · rintro (⟨K', hK', hs⟩ | ⟨hn, _⟩)
        · rw [Pi_eq_sum g n K' (fun i hi => by
            have := hK' (i - K'); rwa [Nat.add_sub_cancel' hi] at this)]; exact hs
        · exact absurd ⟨K, hK⟩ hn
    · rw [Pi_eq_zero g n h]
      constructor
      · intro hc; exact Or.inr ⟨h, hc⟩
      · rintro (⟨K', hK', _⟩ | ⟨_, hc⟩)
        · exact absurd ⟨K', hK'⟩ h
        · exact hc
  rw [hset]
  have hy : ∀ i, Measurable (fun g => y i g n = 0) := fun i =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_y i n) measurable_const)
  have hs : ∀ K, Measurable (fun g => ∑ i ∈ range K, y i g n = c) := fun K =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _ => measurable_y i n) measurable_const)
  refine measurableSet_setOfPred.2 (Measurable.or ?_ ?_)
  · exact Measurable.exists fun K => (Measurable.forall fun i => hy (K + i)).and (hs K)
  · exact (Measurable.exists fun K => Measurable.forall fun i => hy (K + i)).not.and measurable_const

lemma measurable_Pi : Measurable Pi_ := measurable_pi_iff.2 measurable_Pi_apply

instance : IsProbabilityMeasure eta := by
  unfold eta; exact (Measure.isProbabilityMeasure_map_iff measurable_Pi.aemeasurable).2 inferInstance

lemma Pi_add_Q (g : Ω) (hg : LocFin g) : Pi_ (QΩ + g) = qgca (· + ·) (Pi_ g) := by
  funext n
  obtain ⟨K1, h1⟩ := hg n
  obtain ⟨K2, h2⟩ := hg (n + 1)
  simp only [qgca]
  rw [Pi_eq_sum g n (K1 + K2) (fun i hi => h1 i (by omega)),
    Pi_eq_sum g (n + 1) (K1 + K2) (fun i hi => h2 i (by omega)),
    Pi_eq_sum (QΩ + g) n (K1 + K2) (fun i hi => by
      rw [y_add_Q, h1 i (by omega), h2 i (by omega), add_zero]),
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => y_add_Q i g n

/-! ## Density and Borel–Cantelli -/

/-- `3^{r+1} · 2^{i+5} ≤ 4^r - 1` when `r ≥ 3i + 17`. -/
lemma numeric_bound (i e : ℕ) (he : 3 * i + 17 ≤ e) : 3 * 3 ^ e * 2 ^ (i + 5) ≤ 4 ^ e - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, e = 3 * i + 17 + t := ⟨e - (3 * i + 17), by omega⟩
  have h1 : 3 * 3 ^ (3 * i + 17 + t) * 2 ^ (i + 5) = (3 ^ 18 * 2 ^ 5) * (54 ^ i * 3 ^ t) := by
    rw [show (54 : ℕ) = 3 ^ 3 * 2 by norm_num, mul_pow, ← pow_mul]; ring
  have h2 : 4 ^ (3 * i + 17 + t) = 4 ^ 17 * (64 ^ i * 4 ^ t) := by
    rw [show (64 : ℕ) = 4 ^ 3 by norm_num, ← pow_mul]; ring
  have h3 : 54 ^ i * 3 ^ t ≤ 64 ^ i * 4 ^ t :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
  have h4 : 1 ≤ 64 ^ i * 4 ^ t := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [h1, h2]
  set X := 64 ^ i * 4 ^ t
  have h5 : 3 ^ 18 * 2 ^ 5 * (54 ^ i * 3 ^ t) ≤ (4 ^ 17 - 1) * X :=
    Nat.mul_le_mul (by norm_num) h3
  rw [Nat.sub_one_mul] at h5
  norm_num at h5 ⊢
  omega

lemma r_ge3 (i : ℕ) : 3 * i + 17 ≤ r i := by
  induction i with
  | zero => simp [r]
  | succ i ih =>
    have h := Nat.fermatNumber_succ (i + 2)
    have h3 : 17 ≤ Nat.fermatNumber (i + 2) := by simp only [r] at ih; omega
    simp only [r] at ih ⊢
    rw [show i + 1 + 2 = i + 2 + 1 by ring, h]
    have : Nat.fermatNumber (i + 2) + 3 ≤ (Nat.fermatNumber (i + 2) - 1) ^ 2 + 1 := by
      obtain ⟨m, hm⟩ : ∃ m, Nat.fermatNumber (i + 2) = m + 17 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
      rw [hm, Nat.add_sub_assoc (by norm_num)]; nlinarith
    omega

/-- The density bound `2^{-(i+5)}`. -/
noncomputable def dens (i : ℕ) : ENNReal := (2⁻¹ : ENNReal) ^ (i + 5)

lemma tsum_dens_shift (K : ℕ) : ∑' i, dens (K + i) = (2⁻¹ : ENNReal) ^ (K + 4) := by
  unfold dens
  have : ∀ i, (2⁻¹ : ENNReal) ^ (K + i + 5) = (2⁻¹) ^ (K + 5) * (2⁻¹) ^ i := fun i => by
    rw [← pow_add]; ring_nf
  simp_rw [this]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    pow_succ (2⁻¹ : ENNReal) (K + 4), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    mul_one]

lemma tsum_dens : ∑' i, dens i = (2⁻¹ : ENNReal) ^ 4 := by
  simpa using tsum_dens_shift 0

/-- The values of `g_i` at which torus `i` is nonzero at site `n`. -/
noncomputable def badSet (i : ℕ) (n : ℤ) : Finset (ZMod (N i)) :=
  univ.filter (fun b => fi i (b + (n : ZMod (N i))) ≠ 0)

lemma card_badSet (i : ℕ) (n : ℤ) : (badSet i n).card ≤ 3 ^ r i := by
  have h : (univ.filter (fun b : ZMod (N i) => fi i b ≠ 0)).card ≤ 3 ^ r i :=
    @card_helZ_ne_zero (r i) (r_pos i) (inferInstanceAs (NeZero (N i)))
  refine le_trans (le_of_eq ?_) h
  unfold badSet
  refine card_nbij' (· + (n : ZMod (N i))) (· - (n : ZMod (N i))) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [coe_filter, mem_univ, true_and] at hb ⊢
    exact hb
  · intro b hb
    simp only [coe_filter, mem_univ, true_and] at hb ⊢
    show fi i (b - n + n) ≠ 0
    rw [sub_add_cancel]; exact hb
  · intro b _; simp
  · intro b _; simp

lemma mem_badSet_iff (i : ℕ) (n : ℤ) (g : Ω) : g.1 i ∈ badSet i n ↔ y i g n ≠ 0 := by
  simp [badSet, y]

/-- Conditional density bound: inside a cylinder `C` invariant under `P K · ℤ · one`, torus
`i ≥ K` is nonzero at a given site on at most a fraction `3 · 3^{r i}/N i ≤ dens i` of `C`. -/
lemma bound_y_ne_zero {i K : ℕ} (hK : K ≤ i) {C : Set Ω} (hC : MeasurableSet C)
    (hCi : ∀ (n : ℤ) (g : Ω), intΩ (n * P K) + g ∈ C ↔ g ∈ C) (n : ℤ) :
    haar (C ∩ {g | y i g n ≠ 0}) ≤ dens i * haar C := by
  have h := piece_bound_finset hK hC hCi (badSet i n)
  have hset : C ∩ {g | y i g n ≠ 0} = C ∩ {g | g.1 i ∈ badSet i n} := by
    ext g; simp [mem_badSet_iff]
  rw [hset]
  have hN : (0 : ENNReal) < N i := by have := N_ge i; exact_mod_cast (show 0 < N i by omega)
  have hcard := card_badSet i n
  have hnum := numeric_bound i (r i) (r_ge3 i)
  -- `N i * x ≤ 3 * card * haar C` and `3 * card * 2^(i+5) ≤ N i`
  have key : (N i : ENNReal) * haar (C ∩ {g | g.1 i ∈ badSet i n}) * 2 ^ (i + 5)
      ≤ (N i : ENNReal) * haar C := by
    calc (N i : ENNReal) * haar (C ∩ {g | g.1 i ∈ badSet i n}) * 2 ^ (i + 5)
        ≤ 3 * (badSet i n).card * haar C * 2 ^ (i + 5) := by gcongr
      _ = ((3 * (badSet i n).card * 2 ^ (i + 5) : ℕ) : ENNReal) * haar C := by push_cast; ring
      _ ≤ (N i : ENNReal) * haar C := by
          gcongr
          calc 3 * (badSet i n).card * 2 ^ (i + 5) ≤ 3 * 3 ^ r i * 2 ^ (i + 5) := by gcongr
            _ ≤ N i := hnum
  have hNt : (N i : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have key2 : haar (C ∩ {g | g.1 i ∈ badSet i n}) * 2 ^ (i + 5) ≤ haar C := by
    rw [mul_assoc] at key
    exact (ENNReal.mul_le_mul_iff_right hN.ne' hNt).1 key
  unfold dens
  rw [← ENNReal.inv_pow]
  calc haar (C ∩ {g | g.1 i ∈ badSet i n})
      = haar (C ∩ {g | g.1 i ∈ badSet i n}) * 2 ^ (i + 5) * (2 ^ (i + 5))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
    _ ≤ haar C * (2 ^ (i + 5))⁻¹ := by gcongr
    _ = (2 ^ (i + 5))⁻¹ * haar C := mul_comm _ _

lemma univ_inv (K : ℕ) : ∀ (n : ℤ) (g : Ω), intΩ (n * P K) + g ∈ (Set.univ : Set Ω) ↔ g ∈ Set.univ :=
  fun _ _ => by simp

lemma haar_y_ne_zero (i : ℕ) (n : ℤ) : haar {g | y i g n ≠ 0} ≤ dens i := by
  have := bound_y_ne_zero (Nat.zero_le i) MeasurableSet.univ (univ_inv 0) n
  simpa using this

lemma ae_locFin : ∀ᵐ g ∂haar, LocFin g := by
  unfold LocFin
  rw [ae_all_iff]
  intro n
  have hs : (∑' i, haar {g | y i g n ≠ 0}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i => haar_y_ne_zero i n)
    rw [tsum_dens]; simp
  filter_upwards [ae_eventually_notMem hs] with g hg
  obtain ⟨K, hK⟩ := eventually_atTop.1 hg
  exact ⟨K, fun i hi => by simpa using hK i hi⟩

/-! ## Invariance and ergodicity -/

lemma intΩ_neg_one : intΩ (-1) = -oneΩ := by simp [intΩ]

lemma eta_shift : eta.map shift = eta := by
  rw [eta, Measure.map_map (by unfold shift; fun_prop) measurable_Pi]
  have : shift ∘ Pi_ = Pi_ ∘ (intΩ (-1) + ·) := by
    funext g; rw [Function.comp_apply, Function.comp_apply, Pi_add_int]; rfl
  rw [this, ← Measure.map_map measurable_Pi (measurable_const_add _), haar_map_add]

lemma eta_qgca : eta.map (qgca (· + ·)) = eta := by
  rw [eta, Measure.map_map (by unfold qgca; fun_prop) measurable_Pi]
  have : qgca (· + ·) ∘ Pi_ =ᵐ[haar] Pi_ ∘ (QΩ + ·) := by
    filter_upwards [ae_locFin] with g hg
    rw [Function.comp_apply, Function.comp_apply, Pi_add_Q g hg]
  rw [Measure.map_congr this, ← Measure.map_map measurable_Pi (measurable_const_add _),
    haar_map_add]

lemma eta_ergodic : IsErgodicFor shift eta := by
  refine ⟨eta_shift, fun s hs hinv => ?_⟩
  have hpre : (fun g : Ω => oneΩ + g) ⁻¹' (Pi_ ⁻¹' s) = Pi_ ⁻¹' s := by
    ext g
    simp only [Set.mem_preimage]
    have h1 : Pi_ (oneΩ + g) = fun n => Pi_ g (n + 1) := by
      rw [show oneΩ = intΩ 1 by simp [intΩ], Pi_add_int]
    rw [h1]
    have h2 : shift (fun n => Pi_ g (n + 1)) = Pi_ g := by
      funext n; simp [shift]
    conv_lhs => rw [← hinv]
    rw [Set.mem_preimage, h2]
  have := ergodic_one.toPreErgodic.prob_eq_zero_or_one
    (measurable_Pi hs).nullMeasurableSet (by rw [hpre])
  rwa [eta, Measure.map_apply measurable_Pi hs]

end Pivato
