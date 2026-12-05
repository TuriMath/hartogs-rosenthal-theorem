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

/-- The part of the Cauchy–Pompeiu integral away from `K` lies in the closure of the rational
functions. -/
lemma away_mem_closure {K S : Set ℂ} [CompactSpace K] (hS : IsCompact S) {d : ℝ} (hd : 0 < d)
    (hSK : ∀ z ∈ S, ∀ l ∈ K, d ≤ ‖z - l‖) (c : ℂ → ℂ) (hc : ContinuousOn c S) :
    (∫ z in S, c z • kern K z) ∈ (ratSub K).topologicalClosure := by
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  have hcont : ContinuousOn (fun z => c z • kern K z) S := hc.smul (kern_continuousOn hd hSK)
  have h := integral_mem_closed_submodule ((ratSub K).topologicalClosure.restrictScalars ℝ)
    (by simpa using (ratSub K).isClosed_topologicalClosure)
    (μ := volume.restrict S) (f := fun z => c z • kern K z) ?_ (hcont.integrableOn_compact hS)
  · simpa using h
  · filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    simp only [Submodule.restrictScalars_mem]
    exact (ratSub K).le_topologicalClosure ((ratSub K).smul_mem _ (kern_mem z))

lemma eval_integral_kern {K S : Set ℂ} [CompactSpace K] (hS : IsCompact S) {d : ℝ} (hd : 0 < d)
    (hSK : ∀ z ∈ S, ∀ l ∈ K, d ≤ ‖z - l‖) (c : ℂ → ℂ) (hc : ContinuousOn c S) (l : K) :
    (∫ z in S, c z • kern K z) l = ∫ z in S, c z / (z - l) := by
  have hcont : ContinuousOn (fun z => c z • kern K z) S := hc.smul (kern_continuousOn hd hSK)
  have hint : IntegrableOn (fun z => c z • kern K z) S volume := hcont.integrableOn_compact hS
  have := (ContinuousMap.evalCLM ℂ l).integral_comp_comm hint
  simp only [ContinuousMap.evalCLM_apply] at this
  rw [← this]
  refine setIntegral_congr_fun hS.measurableSet fun z hz => ?_
  have hzK : z ∉ K := fun h => by have := hSK z hz z h; simp at this; linarith
  simp [kern_apply hzK, div_eq_mul_inv]

/-- Small-set estimate for the Cauchy–Pompeiu integrand. -/
lemma norm_integral_small {M δ : ℝ} (hM0 : 0 ≤ M) (hδ : 0 < δ) (hM : ∀ z, ‖dbar φ z‖ ≤ M)
    (U : Set ℂ) (hU : volume U ≤ ENNReal.ofReal (δ ^ 2)) (l : ℂ) :
    ‖∫ z in U, dbar φ z / (z - l)‖ ≤ M * ((2 * Real.pi + 1) * δ) := by
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have h1 : ∫⁻ z in U, ENNReal.ofReal ‖dbar φ z / (z - l)‖
      ≤ ENNReal.ofReal M * ENNReal.ofReal ((2 * Real.pi + 1) * δ) := by
    calc ∫⁻ z in U, ENNReal.ofReal ‖dbar φ z / (z - l)‖
        ≤ ∫⁻ z in U, ENNReal.ofReal M * ENNReal.ofReal (1 / ‖z - l‖) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hM0, norm_div]
          exact ENNReal.ofReal_le_ofReal (by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (hM z) (norm_nonneg _))
      _ = ENNReal.ofReal M * ∫⁻ z in U, ENNReal.ofReal (1 / ‖z - l‖) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact lintegral_small_set_inv hδ l U hU
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0,
    ENNReal.toReal_ofReal (by positivity)] at h2

theorem approx_C1 {K : Set ℂ} (hK : IsCompact K) (hK0 : volume K = 0) (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r ∈ ratSub K, ∀ l : K, ‖φ l - r l‖ < η := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨M, hM0, hM⟩ := exists_bound_dbar hφ hR
  have hπ := Real.pi_pos
  set δ : ℝ := Real.pi * η / (4 * ((M + 1) * (2 * Real.pi + 1))) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨U, hKU, hUo, hUv⟩ := K.exists_isOpen_lt_of_lt (ENNReal.ofReal (δ ^ 2))
    (by rw [hK0]; exact ENNReal.ofReal_pos.2 (by positivity))
  set S : Set ℂ := closedBall (0 : ℂ) (max R 0) \ U with hSdef
  have hS : IsCompact S := (isCompact_closedBall _ _).diff hUo
  have hdisj : Disjoint K S := by
    rw [Set.disjoint_left]
    intro x hx hxS
    exact hxS.2 (hKU hx)
  obtain ⟨d, hdpos, hd⟩ := exists_pos_forall_lt_edist hK hS.isClosed hdisj
  have hSK : ∀ z ∈ S, ∀ l ∈ K, (d : ℝ) ≤ ‖z - l‖ := by
    intro z hz l hl
    by_contra hlt
    push Not at hlt
    have h1 := hd l hl z hz
    rw [edist_dist] at h1
    have : dist l z < d := by rwa [dist_comm, dist_eq_norm]
    have h2 : ENNReal.ofReal (dist l z) < d := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hdpos)).2 this
    exact lt_asymm h1 h2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hc : ContinuousOn (dbar φ) S := (continuous_dbar hφ).continuousOn
  have hmem := away_mem_closure (K := K) hS hdR hSK (dbar φ) hc
  have hmem' : (∫ z in S, dbar φ z • kern K z) ∈ closure (ratSub K : Set C(K, ℂ)) := by
    exact hmem
  obtain ⟨r, hr, hdist⟩ := Metric.mem_closure_iff.1 hmem' (Real.pi * η / 4) (by positivity)
  refine ⟨(-(1 / (Real.pi : ℂ))) • r, (ratSub K).smul_mem _ hr, fun l => ?_⟩
  have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  have hCP := cauchy_pompeiu hφ hR l
  have hint := integrable_cp hφ hR l
  have hsplit := integral_add_compl hUo.measurableSet hint
  have hSeq : ∫ z in Uᶜ, dbar φ z / (z - l) = ∫ z in S, dbar φ z / (z - l) := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hUo.measurableSet.compl
      (fun x hx => hx.2) fun x hx => ?_
    have hxB : x ∉ closedBall (0 : ℂ) (max R 0) := fun h => hx.2 ⟨h, hx.1⟩
    simp only [mem_closedBall, dist_zero_right, not_le] at hxB
    rw [dbar_far hR (lt_of_le_of_lt (le_max_left _ _) hxB)]; simp
  have hg := eval_integral_kern (K := K) hS hdR hSK (dbar φ) hc l
  have hU := norm_integral_small hM0 hδ hM U hUv.le l
  have hgl := ContinuousMap.norm_coe_le_norm ((∫ z in S, dbar φ z • kern K z) - r) l
  have hdist' : ‖(∫ z in S, dbar φ z • kern K z) - r‖ < Real.pi * η / 4 := by
    rwa [dist_eq_norm] at hdist
  simp only [ContinuousMap.sub_apply] at hgl
  rw [hg] at hgl
  have hbound : M * ((2 * Real.pi + 1) * δ) ≤ Real.pi * η / 4 := by
    have h4 : δ * (4 * ((M + 1) * (2 * Real.pi + 1))) = Real.pi * η := by
      rw [hδdef]; field_simp
    nlinarith [mul_nonneg hM0 hδ.le, mul_pos hδ (by positivity : 0 < 2 * Real.pi + 1)]
  have key : (Real.pi : ℂ) * (φ l - ((-(1 / (Real.pi : ℂ))) • r) l)
      = -(∫ z in U, dbar φ z / (z - l)) - ((∫ z in S, dbar φ z / (z - l)) - r l) := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [← hSeq] at *
    have : (∫ z in U, dbar φ z / (z - l)) + (∫ z in Uᶜ, dbar φ z / (z - l)) = -(Real.pi : ℂ) * φ l := by
      rw [hsplit, hCP]
    field_simp
    linear_combination this
  have hnorm : (Real.pi) * ‖φ l - ((-(1 / (Real.pi : ℂ))) • r) l‖ < η * Real.pi := by
    have := congrArg norm key
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le] at this
    rw [this]
    calc ‖-(∫ z in U, dbar φ z / (z - l)) - ((∫ z in S, dbar φ z / (z - l)) - r l)‖
        ≤ ‖∫ z in U, dbar φ z / (z - l)‖ + ‖(∫ z in S, dbar φ z / (z - l)) - r l‖ := by
          rw [sub_eq_add_neg]
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_neg]
      _ < η * Real.pi := by nlinarith
  nlinarith

end TuriMath.HartogsRosenthal
