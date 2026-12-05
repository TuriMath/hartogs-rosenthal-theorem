import Mathlib
import Theorems.HartogsRosenthal.CP1
import Theorems.HartogsRosenthal.Kernel
import Theorems.HartogsRosenthal.IntMem
import Theorems.HartogsRosenthal.RatSub

namespace TuriMath.HartogsRosenthal

open MeasureTheory Set Complex Metric
open scoped ENNReal

variable {φ : ℂ → ℂ}

lemma continuous_dbar (hφ : ContDiff ℝ 1 φ) : Continuous (dbar φ) := by
  unfold dbar
  have := hφ.continuous_fderiv one_ne_zero
  have h1 := this.clm_apply (continuous_const (y := (1 : ℂ)))
  have h2 := this.clm_apply (continuous_const (y := I))
  fun_prop

lemma dbar_far {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0) {z : ℂ} (hz : R < ‖z‖) :
    dbar φ z = 0 := by
  simp [dbar, fderiv_eq_zero_of_far hR hz]

lemma exists_bound_dbar (hφ : ContDiff ℝ 1 φ) {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖dbar φ z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_bound_of_continuousOn
    (continuous_dbar hφ).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ max R 0
  · exact (hM z (by simpa using hz)).trans (le_max_left _ _)
  · push Not at hz
    rw [dbar_far hR (lt_of_le_of_lt (le_max_left _ _) hz)]; simp

lemma lintegral_finite_inv {B : Set ℂ} (hB : volume B ≠ ⊤) (l : ℂ) :
    ∫⁻ z in B, ENNReal.ofReal (1 / ‖z - l‖) ≠ ⊤ := by
  set x := (volume B).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hle : volume B ≤ ENNReal.ofReal ((x + 1) ^ 2) := by
    rw [← ENNReal.ofReal_toReal hB]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_small_set_inv (by linarith) l B hle)

lemma integrable_cp (hφ : ContDiff ℝ 1 φ) {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0) (l : ℂ) :
    Integrable (fun z => dbar φ z / (z - l)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_dbar hφ hR
  have hmeas : Measurable (fun z => dbar φ z / (z - l)) :=
    (continuous_dbar hφ).measurable.div (measurable_id.sub_const l)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  set B := closedBall (0 : ℂ) (max R 0)
  have hB : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hpt : ∀ z, ‖dbar φ z / (z - l)‖ₑ ≤
      B.indicator (fun z => ENNReal.ofReal M * ENNReal.ofReal (1 / ‖z - l‖)) z := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, ← ENNReal.ofReal_mul hM0, ← ofReal_norm_eq_enorm, norm_div]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hM z) (norm_nonneg _)
    · rw [indicator_of_notMem hz]
      have : R < ‖z‖ := by
        simp only [B, mem_closedBall, dist_zero_right, not_le] at hz
        exact lt_of_le_of_lt (le_max_left _ _) hz
      simp [dbar_far hR this]
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_finite_inv hB l).lt_top

end TuriMath.HartogsRosenthal
