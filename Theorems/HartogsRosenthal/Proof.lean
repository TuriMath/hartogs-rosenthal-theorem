import Theorems.HartogsRosenthal.A
import Theorems.HartogsRosenthal.Approx
import Theorems.HartogsRosenthal.Smooth

/-!
# Hartogs–Rosenthal: proof

Route (Cauchy–Pompeiu): approximate `f` on `K` by a `C¹` function `φ` with compact support
(Stone–Weierstrass in `z, z̄` plus a smooth cutoff). Then for `l ∈ K`,
`φ l = -(1/π) ∫ ∂̄φ(z)/(z-l) dA`. Cut the integral into a small neighbourhood `U` of `K`
(area small, `∫_U 1/|z-l| ≤ C √area`, uniformly in `l`, because `K` has measure zero) and the rest,
which is a Bochner integral of the kernels `1/(z-·)` (poles off `K`), hence lies in the closure of
the rational functions without poles on `K`.
-/

namespace TuriMath.HartogsRosenthal

open MeasureTheory Set

theorem main : A.Statement := by
  intro K hK hK0 f hf ε hε
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨h, hh, hfh⟩ := exists_smooth_approx K ⟨f, hf⟩ hε2
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set ρ' := max ρ 1 with hρ'
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let b : ContDiffBump (0 : ℂ) := ⟨ρ', ρ' + 1, hρ'pos, by linarith⟩
  set φ : ℂ → ℂ := fun z => ((b z : ℝ) : ℂ) * h z with hφ
  have hφd : ContDiff ℝ 1 φ :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).mul hh
  have hφR : ∀ z : ℂ, ρ' + 1 < ‖z‖ → φ z = 0 := by
    intro z hz
    have : b z = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right]; exact hz.le)
    simp [hφ, this]
  have hφK : ∀ z : K, φ z = h z := by
    intro z
    have : b z = 1 := b.one_of_mem_closedBall (by
      have := hρ z.2
      simp only [Metric.mem_closedBall, dist_zero_right] at this ⊢
      exact this.trans (le_max_left _ _))
    simp [hφ, this]
  obtain ⟨r, hr, hrφ⟩ := approx_C1 hK hK0 hφd hφR hε2
  obtain ⟨p, q, hq, hpq⟩ := hr
  refine ⟨p, q, hq, fun z => ?_⟩
  have h1 := hfh z
  have h2 := hrφ z
  rw [hφK z, hpq z] at h2
  simp only [ContinuousMap.coe_mk] at h1
  calc ‖f z - p.eval (z : ℂ) / q.eval (z : ℂ)‖
      = ‖(f z - h z) + (h z - p.eval (z : ℂ) / q.eval (z : ℂ))‖ := by ring_nf
    _ ≤ ‖f z - h z‖ + ‖h z - p.eval (z : ℂ) / q.eval (z : ℂ)‖ := norm_add_le _ _
    _ < ε := by linarith

end TuriMath.HartogsRosenthal
