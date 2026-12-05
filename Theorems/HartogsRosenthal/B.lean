import Mathlib

/-!
# Hartogs–Rosenthal theorem — statement B (Gauss, blind formalization)

Source (Wikipedia, "Hartogs–Rosenthal theorem", *Statement*; Conway, *A Course in Operator
Theory*, pp. 175–176; Gamelin, *Uniform Algebras*, pp. 46–47; see issue #1), mapped line by line:

* "*K* is a compact subset of the complex plane" → `K : Set ℂ` with `IsCompact K`.
* "with Lebesgue measure zero"                   → the copy of `K` in the real plane,
      `Complex.equivRealProd '' K ⊆ ℝ × ℝ`, has two-dimensional Lebesgue measure zero
      (`volume` on `ℝ × ℝ` is the product of the Lebesgue measures on the two axes).
      This is phrased on `ℝ²` on purpose, rather than with `volume` on `ℂ`.
* "any continuous complex-valued function on *K*" → `f : K → ℂ` (a function on the subtype `K`)
      with `Continuous f` for the subspace topology.
* "rational functions"                            → `z ↦ p(z) / q(z)` with `p q : Polynomial ℂ`
      and `q(z) ≠ 0` for every `z ∈ K`, so the quotient is defined on all of `K`.
* "can be uniformly approximated"                 → for every `ε > 0` there are such `p, q` with
      `‖f z - p(z) / q(z)‖ < ε` for every `z ∈ K`.
-/

namespace TuriMath.HartogsRosenthal.B

open MeasureTheory Polynomial

/-- Hartogs–Rosenthal: on a compact planar set of (two-dimensional) Lebesgue measure zero,
every continuous complex function is a uniform limit of rational functions with no poles on
the set. -/
def Statement : Prop :=
  ∀ (K : Set ℂ), IsCompact K →
    volume (Complex.equivRealProd '' K) = 0 →
    ∀ (f : K → ℂ), Continuous f →
      ∀ ε : ℝ, 0 < ε →
        ∃ p q : Polynomial ℂ,
          (∀ z : K, q.eval (z : ℂ) ≠ 0) ∧
          ∀ z : K, ‖f z - p.eval (z : ℂ) / q.eval (z : ℂ)‖ < ε

/-! ## Sanity section -/

section Sanity

/-- The hypotheses can all hold at once, with a non-trivial `K`: the segment `[0, 1] ⊂ ℝ ⊂ ℂ`
is compact and has planar Lebesgue measure zero. -/
theorem segment_hyps :
    IsCompact (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) ∧
    volume (Complex.equivRealProd '' (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) = 0 := by
  refine ⟨isCompact_Icc.image Complex.continuous_ofReal, ?_⟩
  have h : Complex.equivRealProd '' (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)
      = Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      simp only [Complex.equivRealProd_apply, Complex.ofReal_re, Complex.ofReal_im,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hx, rfl⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨(a : ℂ), ⟨a, ha, rfl⟩, by simp [Complex.equivRealProd_apply]⟩
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

/-- A continuous function on the segment, `f z = conj z` (the restriction of a nowhere
holomorphic function on `ℂ`). The hypotheses of `Statement` apply to it. -/
example : Continuous (fun z : (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1) => (starRingEnd ℂ) (z : ℂ)) :=
  (Complex.continuous_conj).comp continuous_subtype_val

/-- Concrete check 1: on `K = {0, 1}`, the function `f 0 = 0, f 1 = 1` is matched exactly by the
rational function `z / 1` (here `p = X`, `q = 1`). -/
example : ∃ p q : Polynomial ℂ,
    (∀ z ∈ ({0, 1} : Set ℂ), q.eval z ≠ 0) ∧
    ∀ z ∈ ({0, 1} : Set ℂ), ‖z - p.eval z / q.eval z‖ < (1 / 2 : ℝ) := by
  refine ⟨X, 1, by simp, ?_⟩
  intro z _
  simp

/-- Concrete check 2: on `K = {1, 2}`, `f z = 1 / z` is the rational function `1 / X`;
the denominator `q = X` has no zero on `K` (`q(1) = 1`, `q(2) = 2`). -/
example : ∃ p q : Polynomial ℂ,
    (∀ z ∈ ({1, 2} : Set ℂ), q.eval z ≠ 0) ∧
    ∀ z ∈ ({1, 2} : Set ℂ), ‖1 / z - p.eval z / q.eval z‖ < (1 / 10 : ℝ) := by
  refine ⟨1, X, ?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl <;> norm_num
  · intro z _
    simp

/-- Concrete check 3: a single point has planar measure zero, so `K = {0}` satisfies the
hypotheses. -/
example : volume (Complex.equivRealProd '' ({0} : Set ℂ)) = 0 := by
  rw [Set.image_singleton]; exact measure_singleton _

/-- The pole condition is not vacuous: `q = X` vanishes at `0`, so `1 / X` is *not* an admissible
rational function on `K = {0, 1}`. -/
example : ¬ ∀ z ∈ ({0, 1} : Set ℂ), (X : Polynomial ℂ).eval z ≠ 0 := by
  intro h; exact h 0 (by simp) (by simp)

end Sanity

end TuriMath.HartogsRosenthal.B
