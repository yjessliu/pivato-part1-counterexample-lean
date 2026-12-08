import Mathlib

/-!
# Statement: part 1 of Pivato's conjecture, and a counterexample

M. Pivato, *Invariant measures for bipermutative cellular automata*, arXiv:math/0306211 (published in
Discrete Contin. Dyn. Syst. 2005), last paragraph:

> **Conjecture:** Let `(𝒜,*)` be a quasigroup and let `Φ : 𝒜^ℤ → 𝒜^ℤ` be the corresponding QGCA.
> Let `μ` be a `Φ`-invariant and `σ`-ergodic measure.
> 1. If `μ` has full support, then `μ = λ`.
> 2. If `(𝒜,*)` is simple (ie. has no nontrivial quotients), and `h_μ(Φ) > 0`, then `μ = λ`.

Pivato's conventions (introduction of the paper):
* `𝒜` is a finite, discretely topologised set; `𝒜^ℤ` carries the product topology.
* `σ` is the shift `σ(a)_z = a_{z-1}` (it moves sequences to the right).
* A quasigroup is a finite set with an operation `*` whose multiplication table is a Latin square.
* The QGCA of `*` is the nearest-neighbour cellular automaton `Φ(a)_z = a_z * a_{z+1}`.
* `λ` is the uniform Bernoulli measure: the coordinates are independent and uniform on `𝒜`.

We state part 1 (`PivatoPart1`) and the counterexample (`PivatoCounterexample`): a Borel
probability measure on `(ZMod 2)^ℤ`, invariant under `σ` and under the nearest-neighbour addition
CA `F(x)_n = x_n + x_{n+1}` (the QGCA of the group `(ZMod 2, +)`), ergodic for `σ`, of full support,
and not the uniform Bernoulli measure.  Both are proved in the other files:
`Pivato.pivatoCounterexample` and `Pivato.not_pivatoPart1` (in `Pivato/Main.lean`).

Measures on `ℤ → A` use Mathlib's product σ-algebra, which for a finite discrete alphabet is the
Borel σ-algebra of the product topology (see the sanity checks at the end).
-/

open MeasureTheory

namespace Pivato

/-- Pivato's shift `σ(a)_z = a_{z-1}`. -/
def shift {A : Type*} (a : ℤ → A) : ℤ → A := fun z => a (z - 1)

/-- The quasigroup cellular automaton (QGCA) of the operation `op`: `Φ(a)_z = a_z * a_{z+1}`. -/
def qgca {A : Type*} (op : A → A → A) (a : ℤ → A) : ℤ → A := fun z => op (a z) (a (z + 1))

/-- `op` is a quasigroup operation: its multiplication table is a Latin square, i.e. every row
`b ↦ a * b` and every column `a ↦ a * b` is a bijection. -/
def IsQuasigroup {A : Type*} (op : A → A → A) : Prop :=
  (∀ a, Function.Bijective (op a)) ∧ (∀ b, Function.Bijective (fun a => op a b))

/-- `μ` is invariant under `T` and ergodic for `T`: every measurable `T`-invariant set has measure
`0` or `1`. -/
def IsErgodicFor {α : Type*} [MeasurableSpace α] (T : α → α) (μ : Measure α) : Prop :=
  μ.map T = μ ∧ ∀ s : Set α, MeasurableSet s → T ⁻¹' s = s → μ s = 0 ∨ μ s = 1

/-- The cylinder set of sequences that agree with `c` on the finite set of sites `S`. -/
def cylinder {A : Type*} (S : Finset ℤ) (c : ℤ → A) : Set (ℤ → A) := {a | ∀ z ∈ S, a z = c z}

/-- Full support: every cylinder set has positive measure.  (The cylinder sets are a basis of the
product topology, so this says that every nonempty open set has positive measure.) -/
def HasFullSupport {A : Type*} [MeasurableSpace A] (μ : Measure (ℤ → A)) : Prop :=
  ∀ (S : Finset ℤ) (c : ℤ → A), 0 < μ (cylinder S c)

/-- The uniform probability measure on a finite set `A` is a probability measure. -/
instance uniform_isProbability (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset A)) :=
  ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by simp) (by simp)⟩

/-- Pivato's `λ`: the uniform Bernoulli measure on `A^ℤ`, the product of copies of the uniform
probability measure on `A`. -/
noncomputable def bernoulliUniform (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] : Measure (ℤ → A) :=
  Measure.infinitePi (fun _ : ℤ => Measure.uniformOfFinset (Finset.univ : Finset A))

/-- **Part 1 of Pivato's conjecture.**  For every finite discrete alphabet `A` and quasigroup
operation `op` on it, every probability measure on `A^ℤ` which is invariant under the QGCA of `op`,
ergodic for the shift `σ`, and of full support, is the uniform Bernoulli measure. -/
def PivatoPart1 : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (op : A → A → A), IsQuasigroup op →
    ∀ μ : Measure (ℤ → A), IsProbabilityMeasure μ → μ.map (qgca op) = μ → IsErgodicFor shift μ →
      HasFullSupport μ → μ = bernoulliUniform A

/-- **The counterexample.**  A probability measure `η` on `(ZMod 2)^ℤ`, invariant under the shift
and under the nearest-neighbour addition CA `x ↦ (x_n + x_{n+1})_n`, ergodic for the shift, of full
support, and not the uniform Bernoulli measure. -/
def PivatoCounterexample : Prop :=
  ∃ η : Measure (ℤ → ZMod 2), IsProbabilityMeasure η ∧ η.map shift = η ∧
    η.map (qgca (· + ·)) = η ∧ IsErgodicFor shift η ∧ HasFullSupport η ∧
    η ≠ bernoulliUniform (ZMod 2)

/-! ## Sanity checks -/

/-- The product σ-algebra on `(ZMod 2)^ℤ` is the Borel σ-algebra of the product topology. -/
example : BorelSpace (ℤ → ZMod 2) := inferInstance

/-- The maps used with `Measure.map` are measurable (otherwise `map` would silently give `0`). -/
example {A : Type*} [MeasurableSpace A] : Measurable (shift : (ℤ → A) → (ℤ → A)) := by
  unfold shift; fun_prop

example : Measurable (qgca (· + ·) : (ℤ → ZMod 2) → (ℤ → ZMod 2)) := by
  unfold qgca; fun_prop

/-- The shift moves sequences to the right, as in Pivato's paper. -/
example : shift (fun z : ℤ => if z = 0 then (1 : ZMod 2) else 0) 1 = 1 := by simp [shift]

/-- The CA `x ↦ x_n + x_{n+1}` is the QGCA of `(ZMod 2, +)`, and `+` is a quasigroup operation. -/
example : qgca (· + ·) (fun z : ℤ => if z = 0 then (1 : ZMod 2) else 0) (-1) = 1 := by
  simp [qgca]

example : IsQuasigroup (· + · : ZMod 2 → ZMod 2 → ZMod 2) :=
  ⟨fun a => (Equiv.addLeft a).bijective, fun b => (Equiv.addRight b).bijective⟩

/-- `bernoulliUniform` is a probability measure, and it gives every cylinder fixing `M` sites the
mass `|A|^{-M}` (Pivato's defining formula for `λ`); this is proved in `Pivato/NotBernoulli.lean`
(`bernoulliUniform_cylinder`). -/
example (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    IsProbabilityMeasure (bernoulliUniform A) := by
  unfold bernoulliUniform; infer_instance

end Pivato
