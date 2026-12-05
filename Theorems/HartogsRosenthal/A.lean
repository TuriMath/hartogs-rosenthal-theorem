import Mathlib

/-!
# Hartogs–Rosenthal theorem: statement A (Noether)

Source (Wikipedia, "Hartogs–Rosenthal theorem", *Statement*; Conway, *A Course in Operator Theory*,
pp. 175–176; Gamelin, *Uniform Algebras*, pp. 46–47; Hartogs & Rosenthal, Math. Ann. 104 (1931)):

> if *K* is a compact subset of the complex plane with Lebesgue measure zero, then any continuous
> complex-valued function on *K* can be uniformly approximated by rational functions.
-/

namespace TuriMath.HartogsRosenthal.A

open MeasureTheory

/-- **Hartogs–Rosenthal theorem.**

Mapping from the source quote to the Lean:
* "*K* is a compact subset of the complex plane" ↦ `K : Set ℂ` with `IsCompact K`.
* "with Lebesgue measure zero" ↦ `volume K = 0`; `volume` on `ℂ` is Mathlib's Lebesgue measure,
  transported from `ℝ × ℝ` (`Complex.volume_preserving_equiv_real_prod`), i.e. planar measure.
* "any continuous complex-valued function on *K*" ↦ `f : K → ℂ` with `Continuous f`
  (domain the subtype `K`, as the source says "function on *K*"; subspace topology).
* "can be uniformly approximated" ↦ `∀ ε > 0, ∃ …, ∀ z : K, ‖f z - r z‖ < ε` (sup-distance on *K*
  below every positive ε).
* "by rational functions" ↦ `r = p / q` with `p q : Polynomial ℂ` (complex coefficients, variable z)
  and `q` nonvanishing at every point of *K*, so `p(z) / q(z)` is a genuine value on all of *K*
  (no use of Lean's `x / 0 = 0` convention).
-/
def Statement : Prop :=
  ∀ K : Set ℂ, IsCompact K → volume K = 0 →
    ∀ f : K → ℂ, Continuous f →
      ∀ ε : ℝ, 0 < ε →
        ∃ p q : Polynomial ℂ, (∀ z : K, q.eval (z : ℂ) ≠ 0) ∧
          ∀ z : K, ‖f z - p.eval (z : ℂ) / q.eval (z : ℂ)‖ < ε

/-! ## Sanity section

All hypotheses of `Statement` hold together: `K = {0}` is compact with planar measure zero,
a constant function on it is continuous, and `ε = 1 > 0`. -/

example : ∃ K : Set ℂ, IsCompact K ∧ volume K = 0 ∧
    ∃ f : K → ℂ, Continuous f ∧ ∃ ε : ℝ, 0 < ε :=
  ⟨{0}, isCompact_singleton, measure_singleton 0, fun _ => 1, continuous_const, 1, one_pos⟩

/-- A less degenerate witness: the unit circle is compact with planar measure zero, and
`z ↦ conj z` on it is continuous (and not the restriction of a holomorphic function), so the
hypotheses also hold together on an infinite *K* with a genuinely non-holomorphic `f`. -/
example : ∃ K : Set ℂ, IsCompact K ∧ volume K = 0 ∧
    ∃ f : K → ℂ, Continuous f ∧ ∃ ε : ℝ, 0 < ε :=
  ⟨Metric.sphere 0 1, isCompact_sphere 0 1, Measure.addHaar_sphere volume 0 1,
    fun z => (starRingEnd ℂ) (z : ℂ), by fun_prop, 1, one_pos⟩

end TuriMath.HartogsRosenthal.A
