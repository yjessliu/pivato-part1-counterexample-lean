# Part 1 of Pivato's conjecture on quasigroup cellular automata is false: a Lean proof

This repository contains a complete Lean 4 + Mathlib proof that part 1 of a conjecture of M. Pivato fails. The
counterexample is a shift-ergodic measure of full support on two-sided 0/1 sequences that is invariant under the
cellular automaton x ↦ (x_n + x_{n+1})_n and is not the uniform Bernoulli measure.

## The conjecture

M. Pivato, *Invariant measures for bipermutative cellular automata*, arXiv:math/0306211 (Discrete Contin. Dyn. Syst.,
2005), end of the paper:

> **Conjecture:** Let (𝒜,\*) be a quasigroup and let Φ : 𝒜^ℤ → 𝒜^ℤ be the corresponding QGCA. Let μ be a
> Φ-invariant and σ-ergodic measure.
> 1. If μ has full support, then μ = λ.
> 2. If (𝒜,\*) is simple (ie. has no nontrivial quotients), and h_μ(Φ) > 0, then μ = λ.

Pivato's conventions are used throughout:
- 𝒜 is a finite discrete set.
- σ is the shift σ(a)_z = a_{z−1}.
- A quasigroup is an operation whose multiplication table is a Latin square.
- The QGCA of \* is Φ(a)_z = a_z \* a_{z+1}.
- λ is the uniform Bernoulli measure.

**Theorem.** Part 1 is false. The quasigroup (ℤ/2, +) is a counterexample. Its QGCA is
F(x)_n = x_n + x_{n+1}, and there is a Borel probability measure η on (ℤ/2)^ℤ such that:
- η is invariant under σ and under F;
- η is ergodic for σ;
- η gives positive mass to every cylinder set (full support);
- η is not λ.

Part 2 is not addressed.

## The statement

Everything the theorems depend on is in [`Pivato/Statement.lean`](Pivato/Statement.lean). It imports only Mathlib.
The excerpt below leaves out docstrings, the sanity checks, and a short instance proving that the uniform measure on
a finite set is a probability measure, which `Measure.infinitePi` needs.

```lean
def shift {A : Type*} (a : ℤ → A) : ℤ → A := fun z => a (z - 1)

def qgca {A : Type*} (op : A → A → A) (a : ℤ → A) : ℤ → A := fun z => op (a z) (a (z + 1))

def IsQuasigroup {A : Type*} (op : A → A → A) : Prop :=
  (∀ a, Function.Bijective (op a)) ∧ (∀ b, Function.Bijective (fun a => op a b))

def IsErgodicFor {α : Type*} [MeasurableSpace α] (T : α → α) (μ : Measure α) : Prop :=
  μ.map T = μ ∧ ∀ s : Set α, MeasurableSet s → T ⁻¹' s = s → μ s = 0 ∨ μ s = 1

def cylinder {A : Type*} (S : Finset ℤ) (c : ℤ → A) : Set (ℤ → A) := {a | ∀ z ∈ S, a z = c z}

def HasFullSupport {A : Type*} [MeasurableSpace A] (μ : Measure (ℤ → A)) : Prop :=
  ∀ (S : Finset ℤ) (c : ℤ → A), 0 < μ (cylinder S c)

noncomputable def bernoulliUniform (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] : Measure (ℤ → A) :=
  Measure.infinitePi (fun _ : ℤ => Measure.uniformOfFinset (Finset.univ : Finset A))

def PivatoPart1 : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (op : A → A → A), IsQuasigroup op →
    ∀ μ : Measure (ℤ → A), IsProbabilityMeasure μ → μ.map (qgca op) = μ → IsErgodicFor shift μ →
      HasFullSupport μ → μ = bernoulliUniform A

def PivatoCounterexample : Prop :=
  ∃ η : Measure (ℤ → ZMod 2), IsProbabilityMeasure η ∧ η.map shift = η ∧
    η.map (qgca (· + ·)) = η ∧ IsErgodicFor shift η ∧ HasFullSupport η ∧
    η ≠ bernoulliUniform (ZMod 2)
```

The proofs are `theorem pivatoCounterexample : PivatoCounterexample` and `theorem not_pivatoPart1 : ¬ PivatoPart1`
in [`Pivato/Main.lean`](Pivato/Main.lean). [`Axioms.lean`](Axioms.lean) checks both against the frozen `Prop`s by type.

### Hypotheses in plain words

- **No assumed theorems.** There are no `axiom`s and no hypotheses of the form "assume published theorem X".
- **Alphabet.** "Finite discrete alphabet" is a `Fintype` with a measurable structure in which points are measurable.
  For a finite set this is the discrete σ-algebra.
- **Measure space.** Measures on ℤ → A use the product σ-algebra. For (ℤ/2)^ℤ this is the Borel σ-algebra of the
  product topology; `Statement.lean` checks the `BorelSpace` instance.
- **Measures are probability measures.** Pivato's λ is a probability measure, and "σ-ergodic measure" in his setting
  means an ergodic probability measure. Ergodicity includes σ-invariance.
- **Full support.** Every cylinder set has positive mass. The cylinders form a basis of the product topology, so this
  is the same as giving positive mass to every nonempty open set.
- **λ.** It is Mathlib's product of the uniform measures. `bernoulliUniform_cylinder` proves Pivato's defining formula
  for it: a cylinder fixing M sites has mass |𝒜|^(−M).
- **Shift direction.** Pivato's shift moves sequences to the right. A map and its inverse have the same invariant sets,
  so the direction does not matter for ergodicity, but the statement uses his direction.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'Pivato.pivatoCounterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Pivato.not_pivatoPart1' depends on axioms: [propext, Classical.choice, Quot.sound]

These are Lean's three standard axioms only: no `sorry`, no `native_decide` and no added axioms.

## The proof in plain words

1. **Helical sequences.** Let q = 2^e and A = 𝔽₂[s]/(s^q + s + 1). Let ℓ(a) be the constant coefficient of the
   reduced representative of a. Put f(n) = ℓ(s^n).
   - Since s^q = s + 1, we have f(n) + f(n+1) = f(n+q). So F acts on translates of f as a shift by q.
   - By Frobenius, s^(q²) = (s+1)^q = s, so f has period 4^e − 1.
   - At most 3^e of the 4^e − 1 residues carry a 1. Write n = a + qc. Then s^n = s^a(s+1)^c, and the ones of f in
     block c inject into the odd entries of row c of Pascal's triangle. These are counted by the usual doubling
     argument; Lucas' theorem is not needed.
   - Unit windows and the zero window of any length L occur at positions in every residue class mod 3, provided q is
     large compared with L.
2. **The group.** Take exponents r_i = F_{i+2}, the Fermat numbers 17, 257, 65537, … . Let N_i = 4^(r_i) − 1, and let
   Ω be the closure of the multiples of (1, 1, …) in ∏ ℤ/N_i, with its Haar probability measure.
   - Q = (2^(r_i))_i lies in Ω. The reason: 2^(r_0 ⋯ r_n) ≡ 2^(r_i) (mod N_i) for i ≤ n, because all r_i are odd.
3. **The measure.** Put Π(g)_n = Σ_i f_i(g_i + n) and η = Π_*(Haar).
   - By Borel–Cantelli the sum is locally finite almost surely, since the densities are summable.
   - Π(g + 1) is the shift of Π(g), and Π(g + Q) = F(Π(g)). Translations preserve Haar measure, so η is invariant
     under σ and F.
4. **Ergodic.** The preimage under Π of a σ-invariant set is invariant under g ↦ g + 1. Rotation by an element whose
   multiples are dense is ergodic (Mathlib's `ergodic_add_left_of_denseRange_zsmul`).
5. **Full support.** Take a word w of length L. Choose an integer m such that the first 3L tori, placed at m, produce
   exactly w on the window:
   - the first L tori are left alone;
   - each of the next L tori adds a unit window where needed;
   - the last L tori add zero windows.

   Each step moves m by a multiple of N_0 ⋯ N_{k−1}. This works because gcd(N_k, N_0 ⋯ N_{k−1}) divides 3.

   The cylinder C = {g_i = m for i < 3L} is open and nonempty, so it has positive Haar mass. Translating inside C by
   multiples of N_0 ⋯ N_{3L−1} shows that each value of a later coordinate has at most 3/N_i of the mass of C. Hence
   the later tori spoil the window on at most half of C.
6. **Not λ.** η{x_0 = 1} ≤ Σ_i 2^(−(i+5)) = 1/16, but λ gives this cylinder mass 1/2.

| File | Content |
|---|---|
| `Statement.lean` | definitions, `PivatoPart1`, `PivatoCounterexample`, sanity checks |
| `Omega.lean` | parameters, gcd facts, the group Ω, Haar measure, ergodic rotation, Q ∈ Ω, translate-counting bound |
| `Helix.lean` | the helical sequence: recurrence, period, unit and zero windows |
| `Density.lean` | at most 3^e ones per period |
| `Measure.lean` | the sum map, η, Borel–Cantelli, invariance, ergodicity |
| `NotBernoulli.lean` | cylinder formula for λ; η ≠ λ |
| `Support.lean` | full support |
| `Main.lean` | the two main theorems |

## Deviations from the note

The formalization follows the construction in the note (see Credits) with these changes. None of them changes the
theorem.

- **Exponents.** The exponents are Fermat numbers F_{i+2} instead of the primes ≥ 5. Fermat numbers are odd and
  pairwise coprime, and they are ≡ 2 (mod 3), so their periods share only the factor 3, as in the note.
- **Periods.** The period used is 4^r − 1, not necessarily the least period. Nothing needs the least period.
- **Ω.** Ω is defined as the closure of the multiples of (1, 1, …), so the density of these multiples holds by
  definition. Q ∈ Ω is proved with the 2^(r_0 ⋯ r_n) argument above, not with the Chinese remainder theorem. The
  note's description Ω ≅ ℤ/3 × ∏ ℤ/M_i is not formalized; the conditional estimates use translations instead.
- **Not λ.** The note uses discrete spectrum. The formalization uses the bound η{x_0 = 1} ≤ 1/16.
- **λ.** λ is Mathlib's infinite product of uniform measures, and its cylinder formula is proved.
- **Not formalized.** The ℤ² statement on Ledrappier's three-dot shift. The note's other properties of η: discrete
  spectrum, zero entropy, non-atomicity, exact least periods and exact densities.

## Credits

The construction is from the note "Ergodic invariant measures of full support on Ledrappier's three-dot
shift that are not Haar", aiXiv:2612.02578 (https://aixiv.online/abs/2612.02578), Section "Pivato's conjecture, part 1: a counterexample".

## Use of generative AI

The construction and its proof were found by AI agents (Anthropic Claude models, run in Claude Code) in a research
program directed by the author in December 2026, and were checked by two AI referees. This Lean formalization was
written by an AI agent on 7 December 2026. The formal statement `PivatoPart1` was compared with Pivato's wording (arXiv
math/0306211) by an independent AI auditor, not by a human expert; readers should check `Pivato/Statement.lean`
themselves (it is short). The Lean kernel checks the proof, and anyone can rerun the check above.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache 2.0; see [LICENSE](LICENSE).
