import Pivato.NotBernoulli
import Pivato.Support

/-!
# Main theorems: the counterexample, and part 1 of Pivato's conjecture is false
-/

open MeasureTheory

namespace Pivato

/-- **The counterexample** `η`: invariant under the shift and under `x ↦ (x_n + x_{n+1})_n`,
ergodic for the shift, of full support, and not the uniform Bernoulli measure. -/
theorem pivatoCounterexample : PivatoCounterexample :=
  ⟨eta, inferInstance, eta_shift, eta_qgca, eta_ergodic, eta_fullSupport, eta_ne_bernoulli⟩

/-- **Part 1 of Pivato's conjecture is false.** -/
theorem not_pivatoPart1 : ¬ PivatoPart1 := by
  intro h
  exact eta_ne_bernoulli (h (ZMod 2) (· + ·)
    ⟨fun a => (Equiv.addLeft a).bijective, fun b => (Equiv.addRight b).bijective⟩
    eta inferInstance eta_qgca eta_ergodic eta_fullSupport)

end Pivato
