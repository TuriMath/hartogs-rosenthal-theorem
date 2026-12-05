import Mathlib

namespace TuriMath.HartogsRosenthal

open MeasureTheory

lemma integral_mem_closed_submodule {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (W : Submodule ℝ E) (hW : IsClosed (W : Set E))
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : ∀ᵐ x ∂μ, f x ∈ W)
    (hfi : Integrable f μ) : ∫ x, f x ∂μ ∈ W := by
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    simp [this]
  · have hpos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
      ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
    have hfi' : Integrable f ((μ Set.univ)⁻¹ • μ) := hfi.smul_measure (by simp [h0])
    have hmem := Convex.integral_mem (μ := (μ Set.univ)⁻¹ • μ) (W.convex) hW
      (Measure.ae_smul_measure hf _) hfi'
    rw [integral_smul_measure] at hmem
    have := W.smul_mem (μ Set.univ).toReal hmem
    rw [smul_smul] at this
    simp only [ENNReal.toReal_inv] at this
    rwa [mul_inv_cancel₀ hpos.ne', one_smul] at this

end TuriMath.HartogsRosenthal
