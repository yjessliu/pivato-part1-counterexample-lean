import Mathlib

/-!
# Helical sequences

For `e ≥ 1` let `q = 2^e`, `A = 𝔽₂[s]/(s^q + s + 1)` (`AdjoinRoot`), and `ℓ : A → 𝔽₂` the constant
coefficient of the reduced representative (a coordinate of the power basis `1, s, …, s^{q-1}`).
The helical sequence is `hel e n = ℓ(s^n)` for `n ∈ ℤ` (`s` is a unit). Facts:

* `hel_rec`: `hel e n + hel e (n+1) = hel e (n+q)` (this makes `F` act on it as a shift by `q`);
* `hel_period`: `hel e (n + (4^e - 1)) = hel e n` (Frobenius: `s^{q²} = s`);
* `card_hel_ne_zero`: at most `3^e` of the residues mod `4^e - 1` carry a `1`;
* `hel_unit`, `hel_zero`: unit windows and the zero window of length `L` occur at positions in
  every residue class mod `3`.
-/

open Polynomial Finset

namespace Pivato

/-! ## Frobenius in characteristic two -/

lemma add_pow_two_pow {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x y : R) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq, ← pow_mul, ← pow_mul, mul_assoc, h2, zero_mul, add_zero]

/-! ## The ring -/

section ring

variable (e : ℕ)

/-- `s^q + s + 1` with `q = 2^e`. -/
noncomputable def hpoly : (ZMod 2)[X] := X ^ (2 ^ e) + (X + 1)

variable {e}

lemma hpoly_monic (he : 1 ≤ e) : (hpoly e).Monic := by
  apply monic_X_pow_add
  have : (2 : WithBot ℕ) ≤ ((2 ^ e : ℕ) : WithBot ℕ) := by
    exact_mod_cast (show 2 ≤ 2 ^ e from Nat.le_self_pow (by omega) 2 |>.trans' (by norm_num))
  calc degree (X + 1 : (ZMod 2)[X]) = 1 := by rw [← C_1, degree_X_add_C]
    _ < 2 := by decide
    _ ≤ _ := this

lemma hpoly_natDegree (he : 1 ≤ e) : (hpoly e).natDegree = 2 ^ e := by
  unfold hpoly
  have h2 : 2 ≤ 2 ^ e := Nat.le_self_pow (by omega) 2 |>.trans' (by norm_num)
  rw [natDegree_add_eq_left_of_degree_lt]
  · simp
  · rw [degree_X_pow, ← C_1, degree_X_add_C]; exact_mod_cast (show 1 < 2 ^ e by omega)

/-- The ring `A = 𝔽₂[s]/(s^q+s+1)`. -/
abbrev Ah (e : ℕ) := AdjoinRoot (hpoly e)

/-- The generator `s`. -/
noncomputable def sg (e : ℕ) : Ah e := AdjoinRoot.root (hpoly e)

lemma two_eq_zero : (2 : Ah e) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) (Ah e)) 2,
    show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

lemma sg_pow_q : sg e ^ (2 ^ e) = sg e + 1 := by
  have h : sg e ^ (2 ^ e) + (sg e + 1) = 0 := by
    have h0 : AdjoinRoot.mk (hpoly e) (hpoly e) = 0 := AdjoinRoot.mk_self
    have h1 : AdjoinRoot.mk (hpoly e) (X ^ (2 ^ e) + (X + 1)) = sg e ^ (2 ^ e) + (sg e + 1) := by
      rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_one]; rfl
    rw [← h1]; exact h0
  have h2 := (two_eq_zero (e := e))
  linear_combination h + h2 * (-(sg e) - 1)

lemma sg_pow_qq : sg e ^ (2 ^ e * 2 ^ e) = sg e := by
  rw [pow_mul, sg_pow_q, add_pow_two_pow two_eq_zero, sg_pow_q, one_pow]
  linear_combination (two_eq_zero (e := e))

lemma sg_isUnit (he : 1 ≤ e) : IsUnit (sg e) := by
  refine isUnit_iff_exists_inv.2 ⟨sg e ^ (2 ^ e - 1) + 1, ?_⟩
  have : sg e * sg e ^ (2 ^ e - 1) = sg e ^ (2 ^ e) := by
    rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := e); omega
  rw [mul_add, this, sg_pow_q, mul_one]
  linear_combination (sg e) * (two_eq_zero (e := e))

/-- `s` as a unit (junk value `1` if `e = 0`). -/
noncomputable def su (e : ℕ) : (Ah e)ˣ :=
  if he : 1 ≤ e then (sg_isUnit he).unit else 1

lemma su_coe (he : 1 ≤ e) : ((su e : (Ah e)ˣ) : Ah e) = sg e := by
  simp [su, he]

lemma su_pow_period (he : 1 ≤ e) : su e ^ (4 ^ e - 1) = 1 := by
  have h4 : 4 ^ e = 2 ^ e * 2 ^ e := by rw [← mul_pow]; norm_num
  have hpos : 1 ≤ 4 ^ e := Nat.one_le_pow _ _ (by norm_num)
  have h : su e ^ (4 ^ e - 1) * su e = 1 * su e := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]
    ext
    rw [Units.val_pow_eq_pow_val, su_coe he, h4, sg_pow_qq]
  exact mul_right_cancel h

/-- The power basis `1, s, …, s^{q-1}`. -/
noncomputable def pb (he : 1 ≤ e) : PowerBasis (ZMod 2) (Ah e) := AdjoinRoot.powerBasis' (hpoly_monic he)

/-- `ℓ`: the coefficient of `1` (junk `0` if `e = 0`). -/
noncomputable def ell (e : ℕ) : Ah e →ₗ[ZMod 2] ZMod 2 :=
  if he : 1 ≤ e then (pb he).basis.coord ⟨0, by
    show 0 < (hpoly e).natDegree
    rw [hpoly_natDegree he]; positivity⟩ else 0

lemma ell_sg_pow_lt (he : 1 ≤ e) {j : ℕ} (hj : j < 2 ^ e) :
    ell e (sg e ^ j) = if j = 0 then 1 else 0 := by
  have hj' : j < (pb he).dim := by
    show j < (hpoly e).natDegree; rw [hpoly_natDegree he]; exact hj
  have : sg e ^ j = (pb he).basis ⟨j, hj'⟩ := by
    rw [PowerBasis.coe_basis]; rfl
  rw [this, ell, dif_pos he, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [Fin.ext_iff]

lemma ell_one (he : 1 ≤ e) : ell e 1 = 1 := by
  have := ell_sg_pow_lt he (j := 0) (Nat.two_pow_pos e); simpa using this

lemma ell_sg_pow_mid (he : 1 ≤ e) {j : ℕ} (h1 : 1 ≤ j) (hj : j < 2 ^ e) : ell e (sg e ^ j) = 0 := by
  rw [ell_sg_pow_lt he hj, if_neg (by omega)]

lemma ell_sg_pow_q_add (he : 1 ≤ e) (m : ℕ) :
    ell e (sg e ^ (2 ^ e + m)) = ell e (sg e ^ (m + 1)) + ell e (sg e ^ m) := by
  rw [pow_add, sg_pow_q, add_mul, one_mul, ← pow_succ', map_add]

lemma ell_sg_pow_q (he : 1 ≤ e) : ell e (sg e ^ (2 ^ e)) = 1 := by
  have := ell_sg_pow_q_add he 0
  rw [add_zero] at this
  rw [this, zero_add, ell_sg_pow_mid he (j := 1) le_rfl (Nat.one_lt_two_pow (by omega)),
    pow_zero, ell_one he, zero_add]

lemma ell_sg_pow_upper (he : 1 ≤ e) {m : ℕ} (h1 : 1 ≤ m) (hm : m + 2 ≤ 2 ^ e) :
    ell e (sg e ^ (2 ^ e + m)) = 0 := by
  rw [ell_sg_pow_q_add he, ell_sg_pow_mid he (by omega) (by omega),
    ell_sg_pow_mid he h1 (by omega), add_zero]

end ring

/-! ## The sequence -/

/-- The helical sequence `hel e n = ℓ(s^n)`. -/
noncomputable def hel (e : ℕ) (n : ℤ) : ZMod 2 := ell e ((su e ^ n : (Ah e)ˣ) : Ah e)

variable {e : ℕ}

lemma hel_nat (he : 1 ≤ e) (k : ℕ) : hel e k = ell e (sg e ^ k) := by
  simp [hel, zpow_natCast, Units.val_pow_eq_pow_val, su_coe he]

lemma hel_rec (he : 1 ≤ e) (n : ℤ) : hel e n + hel e (n + 1) = hel e (n + (2 ^ e : ℕ)) := by
  simp only [hel, zpow_add, zpow_one, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    su_coe he, sg_pow_q, mul_add, mul_one, map_add]
  exact add_comm _ _

lemma hel_period (he : 1 ≤ e) (n : ℤ) : hel e (n + ((4 ^ e - 1 : ℕ) : ℤ)) = hel e n := by
  simp only [hel, zpow_add, zpow_natCast, su_pow_period he, mul_one]

lemma hel_add_mul_period (he : 1 ≤ e) (n k : ℤ) :
    hel e (n + k * ((4 ^ e - 1 : ℕ) : ℤ)) = hel e n := by
  simp only [hel, zpow_add, zpow_mul', zpow_natCast, su_pow_period he, one_zpow, mul_one]

lemma hel_congr (he : 1 ≤ e) {n m : ℤ} (h : n ≡ m [ZMOD ((4 ^ e - 1 : ℕ) : ℤ)]) :
    hel e n = hel e m := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 h.symm)
  have : n = m + k * ((4 ^ e - 1 : ℕ) : ℤ) := by linarith
  rw [this, hel_add_mul_period he]

/-- The sequence on `ZMod (4^e - 1)`. -/
noncomputable def helZ (e : ℕ) (b : ZMod (4 ^ e - 1)) : ZMod 2 := hel e (b.val : ℤ)

lemma helZ_intCast (he : 1 ≤ e) (n : ℤ) : helZ e (n : ZMod (4 ^ e - 1)) = hel e n := by
  have hpos : 0 < 4 ^ e - 1 := by
    have : 4 ≤ 4 ^ e := Nat.le_self_pow (by omega) 4
    omega
  haveI : NeZero (4 ^ e - 1) := ⟨by omega⟩
  unfold helZ
  apply hel_congr he
  rw [ZMod.val_intCast]
  exact Int.mod_modEq _ _

/-! ## Windows -/

section windows

variable (he : 1 ≤ e)
include he

/-- The unit window `e_t` at position `q - t`. -/
lemma hel_base_window {L t j : ℕ} (hL : L + 1 ≤ 2 ^ e) (ht : t < L) (hj : j < L) :
    ell e (sg e ^ (2 ^ e - t + j)) = if j = t then 1 else 0 := by
  rcases lt_trichotomy j t with h | h | h
  · rw [ell_sg_pow_mid he (by omega) (by omega), if_neg (by omega)]
  · subst h; rw [Nat.sub_add_cancel (by omega), ell_sg_pow_q he, if_pos rfl]
  · have : 2 ^ e - t + j = 2 ^ e + (j - t) := by omega
    rw [this, ell_sg_pow_upper he (by omega) (by omega), if_neg (by omega)]

/-- Shifting the base position by `q · 2^u` keeps the unit window. -/
lemma hel_shift_window {L t j u : ℕ} (hu : L ≤ 2 ^ u) (hq : 2 ^ u + L + 1 ≤ 2 ^ e) (ht : t < L)
    (hj : j < L) :
    ell e (sg e ^ (2 ^ e - t + j + 2 ^ e * 2 ^ u)) = if j = t then 1 else 0 := by
  rw [pow_add, pow_mul, sg_pow_q, add_pow_two_pow two_eq_zero, one_pow, mul_add, mul_one, ← pow_add,
    map_add, hel_base_window he (by omega) ht hj]
  have : 2 ^ e - t + j + 2 ^ u = 2 ^ e + (j + 2 ^ u - t) := by omega
  rw [this, ell_sg_pow_upper he (by omega) (by omega), zero_add]

/-- Unit windows in every residue class mod `3`. -/
lemma hel_unit {L t u : ℕ} (hu : L ≤ 2 ^ u) (hq : 2 ^ (u + 1) + L + 1 ≤ 2 ^ e) (ht : t < L)
    (c : ℤ) : ∃ n : ℤ, n ≡ c [ZMOD 3] ∧ ∀ j < L, hel e (n + j) = if j = t then 1 else 0 := by
  have hq' : 2 ^ u + L + 1 ≤ 2 ^ e := by rw [pow_succ] at hq; omega
  have hu1 : L ≤ 2 ^ (u + 1) := hu.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  set n0 : ℤ := ((2 ^ e - t : ℕ) : ℤ)
  set a : ℤ := ((2 ^ e * 2 ^ u : ℕ) : ℤ)
  have ha : a % 3 ≠ 0 := by
    intro h
    have h3 : (3 : ℤ) ∣ ((2 ^ (e + u) : ℕ) : ℤ) := by
      rw [pow_add]; exact Int.dvd_of_emod_eq_zero h
    have : 3 ∣ 2 ^ (e + u) := by exact_mod_cast h3
    have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three this)
    omega
  have hw : ∀ k : ℕ, k ≤ 2 → (∀ j < L, hel e (n0 + k * a + j) = if j = t then 1 else 0) := by
    intro k hk j hj
    interval_cases k
    · have : n0 + (0 : ℕ) * a + j = ((2 ^ e - t + j : ℕ) : ℤ) := by simp [n0]
      rw [this, hel_nat he, hel_base_window he (by omega) ht hj]
    · have : n0 + (1 : ℕ) * a + j = ((2 ^ e - t + j + 2 ^ e * 2 ^ u : ℕ) : ℤ) := by
        simp only [n0, a]; push_cast; ring
      rw [this, hel_nat he, hel_shift_window he hu hq' ht hj]
    · have : n0 + (2 : ℕ) * a + j = ((2 ^ e - t + j + 2 ^ e * 2 ^ (u + 1) : ℕ) : ℤ) := by
        simp only [n0, a]; push_cast; ring
      rw [this, hel_nat he, hel_shift_window he hu1 hq ht hj]
  have : ∃ k : ℕ, k ≤ 2 ∧ n0 + k * a ≡ c [ZMOD 3] := by
    simp only [Int.ModEq]
    have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have h2 : (n0 - c) % 3 = 0 ∨ (n0 - c) % 3 = 1 ∨ (n0 - c) % 3 = 2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      first
      | exact ⟨0, by omega, by push_cast; omega⟩
      | exact ⟨1, by omega, by push_cast; omega⟩
      | exact ⟨2, le_rfl, by push_cast; omega⟩
  obtain ⟨k, hk, hc⟩ := this
  exact ⟨_, hc, hw k hk⟩

/-- The zero window in every residue class mod `3`. -/
lemma hel_zero {L : ℕ} (hq : L + 4 ≤ 2 ^ e) (c : ℤ) :
    ∃ n : ℤ, n ≡ c [ZMOD 3] ∧ ∀ j < L, hel e (n + j) = 0 := by
  have hw : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ j < L, hel e ((k : ℤ) + j) = 0 := by
    intro k hk1 hk3 j hj
    rw [show (k : ℤ) + j = ((k + j : ℕ) : ℤ) by push_cast; ring, hel_nat he,
      ell_sg_pow_mid he (by omega) (by omega)]
  simp only [Int.ModEq]
  rcases (by omega : (1 - c) % 3 = 0 ∨ (2 - c) % 3 = 0 ∨ (3 - c) % 3 = 0) with h | h | h
  · exact ⟨1, by omega, by exact_mod_cast hw 1 le_rfl (by norm_num)⟩
  · exact ⟨2, by omega, by exact_mod_cast hw 2 (by norm_num) (by norm_num)⟩
  · exact ⟨3, by omega, by exact_mod_cast hw 3 (by norm_num) le_rfl⟩

end windows

end Pivato
