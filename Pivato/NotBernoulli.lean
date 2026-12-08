import Pivato.Measure

/-!
# `η` is not the uniform Bernoulli measure

`λ` gives the cylinder `{x | x 0 = 1}` mass `1/2`; `η` gives it mass at most
`Σ_i 2^{-(i+5)} = 1/16`, because `Π(g)(0) = 1` forces some torus to be nonzero at site `0`.
-/

open MeasureTheory Finset

namespace Pivato

/-- Pivato's defining formula for `λ`: a cylinder fixing the sites of `S` has mass `|A|^{-|S|}`. -/
theorem bernoulliUniform_cylinder (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (S : Finset ℤ) (c : ℤ → A) :
    bernoulliUniform A (cylinder S c) = ((Fintype.card A : ENNReal)⁻¹) ^ S.card := by
  have : cylinder S c = Set.pi (S : Set ℤ) (fun z => ({c z} : Set A)) := by
    ext a; simp [cylinder, Set.mem_pi]
  rw [this, bernoulliUniform, Measure.infinitePi_pi _ (fun z _ => MeasurableSet.singleton _)]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _), card_univ]
  rw [prod_const]

lemma eta_zero_one_le : eta {x | x 0 = 1} ≤ (2⁻¹ : ENNReal) ^ 4 := by
  rw [eta, Measure.map_apply measurable_Pi (measurableSet_eq_fun (measurable_pi_apply 0)
    measurable_const)]
  have hsub : Pi_ ⁻¹' {x | x 0 = 1} ⊆ ⋃ i, {g | y i g 0 ≠ 0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hg
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    rw [Pi_eq_sum g 0 0 (fun i _ => h i)] at hg
    simp at hg
  calc haar (Pi_ ⁻¹' {x | x 0 = 1}) ≤ haar (⋃ i, {g | y i g 0 ≠ 0}) := measure_mono hsub
    _ ≤ ∑' i, haar {g | y i g 0 ≠ 0} := measure_iUnion_le _
    _ ≤ ∑' i, dens i := ENNReal.tsum_le_tsum fun i => haar_y_ne_zero i 0
    _ = (2⁻¹ : ENNReal) ^ 4 := tsum_dens

lemma eta_ne_bernoulli : eta ≠ bernoulliUniform (ZMod 2) := by
  intro h
  have h1 := bernoulliUniform_cylinder (ZMod 2) {0} (fun _ => 1)
  have hcyl : cylinder ({0} : Finset ℤ) (fun _ => (1 : ZMod 2)) = {x | x 0 = 1} := by
    ext x; simp [cylinder]
  rw [hcyl, ← h] at h1
  have h2 := eta_zero_one_le
  rw [h1] at h2
  simp only [ZMod.card, card_singleton, pow_one, Nat.cast_ofNat] at h2
  have : (2⁻¹ : ENNReal) ^ 4 < 2⁻¹ := by
    have h3 : (2⁻¹ : ENNReal) ^ 4 = 16⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
    rw [h3]
    exact ENNReal.inv_lt_inv.2 (by norm_num)
  exact absurd h2 (not_le.2 this)

end Pivato
