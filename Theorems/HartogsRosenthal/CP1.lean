import Mathlib

namespace TuriMath.HartogsRosenthal

open MeasureTheory Set Complex

/-- `∂̄ φ = ½ (∂ₓ φ + i ∂ᵧ φ)`. -/
noncomputable def dbar (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I)

/-- polar parametrisation -/
noncomputable def G (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * exp ((p.2 : ℂ) * I)

lemma G_eq (p : ℝ × ℝ) : G p = Complex.polarCoord.symm p := by
  rw [Complex.polarCoord_symm_apply, G, exp_mul_I]
  simp [← ofReal_cos, ← ofReal_sin]

variable {φ : ℂ → ℂ}

lemma hasDerivAt_G_r (r θ : ℝ) :
    HasDerivAt (fun r : ℝ => G (r, θ)) (exp ((θ : ℂ) * I)) r := by
  have := (hasDerivAt_id (r : ℂ)).mul_const (exp ((θ : ℂ) * I))
  simpa [G] using this.comp_ofReal

lemma hasDerivAt_G_θ (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => G (r, θ)) ((r : ℂ) * (I * exp ((θ : ℂ) * I))) θ := by
  have h1 : HasDerivAt (fun x : ℂ => x * I) I (θ : ℂ) := by
    simpa using (hasDerivAt_id (θ : ℂ)).mul_const I
  have h2 := (h1.cexp).const_mul (r : ℂ)
  have := h2.comp_ofReal
  simpa [G, mul_comm, mul_left_comm, mul_assoc] using this

/-- radial derivative -/
noncomputable def Ar (φ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ φ (G p) (exp ((p.2 : ℂ) * I))
/-- angular derivative over r -/
noncomputable def Bθ (φ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ φ (G p) (I * exp ((p.2 : ℂ) * I))

lemma hasDerivAt_phi_r (hφ : ContDiff ℝ 1 φ) (r θ : ℝ) :
    HasDerivAt (fun r : ℝ => φ (G (r, θ))) (Ar φ (r, θ)) r := by
  have hd : HasFDerivAt φ (fderiv ℝ φ (G (r, θ))) (G (r, θ)) :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  exact hd.comp_hasDerivAt r (hasDerivAt_G_r r θ)

lemma hasDerivAt_phi_θ (hφ : ContDiff ℝ 1 φ) (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => φ (G (r, θ))) ((r : ℂ) * Bθ φ (r, θ)) θ := by
  have hd : HasFDerivAt φ (fderiv ℝ φ (G (r, θ))) (G (r, θ)) :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  have := hd.comp_hasDerivAt θ (hasDerivAt_G_θ r θ)
  have e : (r : ℂ) * Bθ φ (r, θ) = fderiv ℝ φ (G (r, θ)) ((r : ℂ) * (I * exp ((θ : ℂ) * I))) := by
    have := (fderiv ℝ φ (G (r, θ))).map_smul r (I * exp ((θ : ℂ) * I))
    simpa [Bθ, Complex.real_smul] using this.symm
  rw [e]; exact this

/-- pointwise identity -/
lemma integrand_eq (p : ℝ × ℝ) (hp : p.1 ≠ 0) :
    p.1 • (dbar φ (G p) / G p) = (1 / 2 : ℂ) * (Ar φ p + I * Bθ φ p) := by
  set u : ℂ := exp ((p.2 : ℂ) * I) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hr : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp
  have hu' : u = (Real.cos p.2 : ℝ) • (1 : ℂ) + (Real.sin p.2 : ℝ) • I := by
    rw [hu, exp_mul_I]; simp [← ofReal_cos, ← ofReal_sin, Complex.real_smul]
  have hIu : I * u = (-Real.sin p.2 : ℝ) • (1 : ℂ) + (Real.cos p.2 : ℝ) • I := by
    rw [hu']; simp only [Complex.real_smul, mul_add, ofReal_neg]; simp; ring_nf; rw [I_sq]; ring
  have hA : Ar φ p = Real.cos p.2 • fderiv ℝ φ (G p) 1 + Real.sin p.2 • fderiv ℝ φ (G p) I := by
    rw [Ar, ← hu, hu', map_add, map_smul, map_smul]
  have hB : Bθ φ p = (-Real.sin p.2) • fderiv ℝ φ (G p) 1 + Real.cos p.2 • fderiv ℝ φ (G p) I := by
    rw [Bθ, hIu, map_add, map_smul, map_smul]
  have hcs : (Real.cos p.2 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq p.2
  have hu2 : u = (Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I := by
    rw [hu, exp_mul_I, ofReal_cos, ofReal_sin]
  rw [hA, hB, dbar]
  simp only [Complex.real_smul, ofReal_neg]
  have hG : G p = (p.1 : ℂ) * u := rfl
  generalize fderiv ℝ φ (G p) 1 = a
  generalize fderiv ℝ φ (G p) I = b
  rw [hG]
  rw [hu2]
  have hinv : ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I)⁻¹
      = (Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ) * I := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination hcs - (Real.sin p.2 : ℂ) ^ 2 * I_sq
  have hpp : (p.1 : ℂ) * (p.1 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr
  simp only [div_eq_mul_inv, mul_inv, hinv]
  linear_combination (1 / 2 * (a + I * b) * ((Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ) * I)) * hpp
    + (-(1 / 2) * b * (Real.sin p.2 : ℂ)) * I_sq

lemma norm_G (p : ℝ × ℝ) : ‖G p‖ = |p.1| := by
  simp [G, Complex.norm_exp_ofReal_mul_I]

lemma continuous_G : Continuous G := by
  unfold G; fun_prop

section

variable (hφ : ContDiff ℝ 1 φ) {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0)

include hR in
lemma fderiv_eq_zero_of_far {z : ℂ} (hz : R < ‖z‖) : fderiv ℝ φ z = 0 := by
  have : φ =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using hR w hw
  rw [this.fderiv_eq]; simp

include hφ in
lemma continuous_Ar : Continuous (Ar φ) := by
  unfold Ar
  have h1 : Continuous fun p : ℝ × ℝ => fderiv ℝ φ (G p) :=
    (hφ.continuous_fderiv one_ne_zero).comp continuous_G
  exact h1.clm_apply (by fun_prop)

include hφ in
lemma continuous_Bθ : Continuous (Bθ φ) := by
  unfold Bθ
  have h1 : Continuous fun p : ℝ × ℝ => fderiv ℝ φ (G p) :=
    (hφ.continuous_fderiv one_ne_zero).comp continuous_G
  exact h1.clm_apply (by fun_prop)

include hR in
lemma Ar_far {p : ℝ × ℝ} (hp : max R 0 < p.1) : Ar φ p = 0 := by
  have : R < ‖G p‖ := by rw [norm_G, abs_of_pos (lt_of_le_of_lt (le_max_right _ _) hp)]; exact lt_of_le_of_lt (le_max_left _ _) hp
  simp [Ar, fderiv_eq_zero_of_far hR this]

include hR in
lemma Bθ_far {p : ℝ × ℝ} (hp : max R 0 < p.1) : Bθ φ p = 0 := by
  have : R < ‖G p‖ := by rw [norm_G, abs_of_pos (lt_of_le_of_lt (le_max_right _ _) hp)]; exact lt_of_le_of_lt (le_max_left _ _) hp
  simp [Bθ, fderiv_eq_zero_of_far hR this]

end

lemma integrableOn_target {F : ℝ × ℝ → ℂ} (hF : Continuous F) {R : ℝ}
    (h0 : ∀ p : ℝ × ℝ, R < p.1 → F p = 0) :
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hK : IntegrableOn F (Icc (-|R|) |R| ×ˢ Icc (-Real.pi) Real.pi) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hK.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, θ⟩ ⟨hm, hn⟩
  apply h0
  by_contra hle
  push Not at hle
  apply hn
  simp only [mem_prod, mem_Icc]
  simp only [mem_prod, mem_Ioi, mem_Ioo] at hm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [hm.1, abs_nonneg R]
  · exact le_trans hle (le_abs_self R)
  · exact hm.2.1.le
  · exact hm.2.2.le

section

variable (hφ : ContDiff ℝ 1 φ) {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0)

lemma G_zero (θ : ℝ) : G (0, θ) = 0 := by simp [G]

include hφ hR in
lemma radial_integral (θ : ℝ) :
    ∫ r in Ioi (0 : ℝ), Ar φ (r, θ) = - φ 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun r : ℝ => φ (G (r, θ)))
    (f' := fun r => Ar φ (r, θ)) (a := 0) (m := 0)
    (fun x _ => hasDerivAt_phi_r hφ x θ) ?_ ?_
  · simpa [G_zero] using h
  · have hc : Continuous fun r : ℝ => Ar φ (r, θ) := (continuous_Ar hφ).comp (by fun_prop)
    refine (hc.continuousOn.integrableOn_Icc (a := 0) (b := max R 0)).of_forall_sdiff_eq_zero
      measurableSet_Ioi ?_
    intro r hr
    apply Ar_far hR
    simp only [mem_sdiff, mem_Ioi, mem_Icc, not_and, not_le] at hr
    exact hr.2 hr.1.le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max R 0)] with r hr
    apply (hR _ _).symm
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
    rw [norm_G]
    simp only [abs_of_pos hr0]
    exact lt_of_le_of_lt (le_max_left _ _) hr

end

lemma G_pi (r : ℝ) : G (r, Real.pi) = G (r, -Real.pi) := by
  simp only [G]
  congr 1
  have h1 : Complex.exp ((Real.pi : ℂ) * I) = -1 := by simp
  have h2 : Complex.exp (((-Real.pi : ℝ) : ℂ) * I) = -1 := by
    push_cast
    rw [neg_mul, Complex.exp_neg, h1]; norm_num
  rw [h1, h2]

section
variable (hφ : ContDiff ℝ 1 φ)

include hφ in
lemma angular_integral {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Bθ φ (r, θ) = 0 := by
  have hc : Continuous fun θ : ℝ => (r : ℂ) * Bθ φ (r, θ) :=
    continuous_const.mul ((continuous_Bθ hφ).comp (by fun_prop))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
    (f := fun θ : ℝ => φ (G (r, θ))) (f' := fun θ => (r : ℂ) * Bθ φ (r, θ))
    (fun θ _ => hasDerivAt_phi_θ hφ r θ) (hc.intervalIntegrable _ _)
  rw [G_pi] at h
  simp only [sub_self] at h
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, integral_const_mul] at h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simpa [hr'] using h

end

section
variable (hφ : ContDiff ℝ 1 φ) {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0)

include hφ hR in
lemma cauchy_pompeiu_zero :
    ∫ z, dbar φ z / z = - (Real.pi : ℂ) * φ 0 := by
  have hAi : IntegrableOn (Ar φ) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=
    integrableOn_target (R := max R 0) (continuous_Ar hφ) (fun p hp => Ar_far hR hp)
  have hBi : IntegrableOn (Bθ φ) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=
    integrableOn_target (R := max R 0) (continuous_Bθ hφ) (fun p hp => Bθ_far hR hp)
  have h1 : ∫ z, dbar φ z / z
      = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (1 / 2 : ℂ) * (Ar φ p + I * Bθ φ p) := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro p hp
    have hp0 : p.1 ≠ 0 := (mem_prod.1 hp).1.out.ne'
    show p.1 • (dbar φ (Complex.polarCoord.symm p) / Complex.polarCoord.symm p) = _
    rw [← G_eq]
    exact integrand_eq p hp0
  have hA : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, Ar φ p = - (2 * Real.pi : ℂ) * φ 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _
      (by rw [Measure.prod_restrict]; exact hAi)]
    simp_rw [radial_integral hφ hR]
    simp only [setIntegral_const, Measure.real]
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul]
    push_cast; ring
  have hB : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, Bθ φ p = 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _
      (by rw [Measure.prod_restrict]; exact hBi)]
    have : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, Bθ φ (r, θ) = 0 :=
      fun r hr => angular_integral hφ hr.out.ne'
    rw [setIntegral_congr_fun measurableSet_Ioi this]; simp
  rw [h1, integral_const_mul, integral_add hAi (hBi.const_mul I), integral_const_mul, hA, hB]
  ring

end

/-- **Cauchy–Pompeiu** for compactly supported `C¹` functions. -/
theorem cauchy_pompeiu {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR : ∀ z : ℂ, R < ‖z‖ → φ z = 0) (l : ℂ) :
    ∫ z, dbar φ z / (z - l) = - (Real.pi : ℂ) * φ l := by
  have h := cauchy_pompeiu_zero (φ := fun z => φ (z + l)) (R := R + ‖l‖)
    (hφ.comp (contDiff_id.add contDiff_const))
    (fun z hz => hR _ (by
      have h3 := norm_sub_norm_le z (-l)
      rw [sub_neg_eq_add, norm_neg] at h3
      linarith))
  have e : ∀ z, dbar (fun z => φ (z + l)) z = dbar φ (z + l) := by
    intro z; simp only [dbar]
    rw [fderiv_comp_add_right l]
  simp only [e, zero_add] at h
  rw [← h]
  rw [← integral_add_right_eq_self (fun z => dbar φ z / (z - l)) l]
  simp

end TuriMath.HartogsRosenthal
