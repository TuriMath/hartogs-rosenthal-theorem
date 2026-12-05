import Mathlib
import Theorems.HartogsRosenthal.CP1

namespace TuriMath.HartogsRosenthal

open MeasureTheory Set Complex Metric
open scoped ENNReal

lemma lintegral_ball_inv {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in ball (0 : ℂ) δ, ENNReal.ofReal (1 / ‖z‖) = ENNReal.ofReal (2 * Real.pi * δ) := by
  rw [← lintegral_indicator measurableSet_ball]
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) δ).indicator (fun z => ENNReal.ofReal (1 / ‖z‖))
        (Complex.polarCoord.symm p) = (Ioo (0 : ℝ) δ ×ˢ univ : Set (ℝ × ℝ)).indicator 1 p := by
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := (mem_prod.1 hp).1
    have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm]; exact abs_of_pos hr
    by_cases h : r < δ
    · have hb : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, hn]; exact h
      rw [indicator_of_mem hb, indicator_of_mem (by simp [hr, h])]
      simp only [hn, smul_eq_mul, Pi.one_apply]
      rw [← ENNReal.ofReal_mul hr.le, mul_one_div_cancel hr.ne', ENNReal.ofReal_one]
    · have hb : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, hn]; exact h
      rw [indicator_of_notMem hb, indicator_of_notMem (by simp [h])]
      simp
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) this]
  rw [lintegral_indicator_one (measurableSet_Ioo.prod MeasurableSet.univ),
    Measure.restrict_apply (measurableSet_Ioo.prod MeasurableSet.univ)]
  have : (Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ)) ∩ (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
      = Ioo (0 : ℝ) δ ×ˢ Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩; simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_univ, and_true, mem_Ioi]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h1, h3⟩
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma lintegral_small_set_inv {δ : ℝ} (hδ : 0 < δ) (l : ℂ) (U : Set ℂ)
    (hU : volume U ≤ ENNReal.ofReal (δ ^ 2)) :
    ∫⁻ z in U, ENNReal.ofReal (1 / ‖z - l‖) ≤ ENNReal.ofReal ((2 * Real.pi + 1) * δ) := by
  set F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) δ).indicator (fun z => ENNReal.ofReal (1 / ‖z‖)) with hF
  have hpt : ∀ z, ENNReal.ofReal (1 / ‖z - l‖) ≤ F (z - l) + ENNReal.ofReal (1 / δ) := by
    intro z
    by_cases h : ‖z - l‖ < δ
    · rw [hF, indicator_of_mem (by simpa using h)]; exact le_self_add
    · push Not at h
      refine le_trans ?_ le_add_self
      exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hδ h)
  calc ∫⁻ z in U, ENNReal.ofReal (1 / ‖z - l‖)
      ≤ ∫⁻ z in U, (F (z - l) + ENNReal.ofReal (1 / δ)) := lintegral_mono hpt
    _ = (∫⁻ z in U, F (z - l)) + ENNReal.ofReal (1 / δ) * volume U := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
    _ ≤ (∫⁻ z, F (z - l)) + ENNReal.ofReal (1 / δ) * ENNReal.ofReal (δ ^ 2) := by
        refine add_le_add (setLIntegral_le_lintegral _ _) ?_
        exact mul_le_mul_right hU _
    _ = ENNReal.ofReal (2 * Real.pi * δ) + ENNReal.ofReal δ := by
        rw [lintegral_sub_right_eq_self F l, hF, lintegral_indicator measurableSet_ball,
          lintegral_ball_inv hδ, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
    _ = ENNReal.ofReal ((2 * Real.pi + 1) * δ) := by
        rw [← ENNReal.ofReal_add (by positivity) hδ.le]; congr 1; ring

end TuriMath.HartogsRosenthal
