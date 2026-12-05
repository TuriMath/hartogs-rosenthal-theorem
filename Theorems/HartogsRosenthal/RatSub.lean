import Mathlib

namespace TuriMath.HartogsRosenthal

open Polynomial

/-- Rational functions with no pole on `K`, as a subspace of `C(K, ℂ)`. -/
def ratSub (K : Set ℂ) : Submodule ℂ C(K, ℂ) where
  carrier := {g | ∃ p q : Polynomial ℂ, (∀ z : K, q.eval (z : ℂ) ≠ 0) ∧
    ∀ z : K, g z = p.eval (z : ℂ) / q.eval (z : ℂ)}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p₁, q₁, hq₁, hf⟩ ⟨p₂, q₂, hq₂, hg⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, fun z => by simp [hq₁ z, hq₂ z], fun z => ?_⟩
    simp only [ContinuousMap.add_apply, hf, hg, eval_add, eval_mul]
    have := hq₁ z; have := hq₂ z
    field_simp
  smul_mem' := by
    rintro c f ⟨p, q, hq, hf⟩
    refine ⟨C c * p, q, hq, fun z => ?_⟩
    simp [hf, mul_div_assoc]

open scoped Classical in
/-- The kernel `λ ↦ 1/(w - λ)` as an element of `C(K,ℂ)` (junk `0` if `w ∈ K`). -/
noncomputable def kern (K : Set ℂ) (w : ℂ) : C(K, ℂ) :=
  if h : w ∉ K then
    ⟨fun l => (w - (l : ℂ))⁻¹, by
      refine Continuous.inv₀ (by fun_prop) fun l => ?_
      intro h0
      apply h
      have : w = (l : ℂ) := sub_eq_zero.1 h0
      rw [this]; exact l.2⟩
  else 0

lemma kern_apply {K : Set ℂ} {w : ℂ} (h : w ∉ K) (l : K) :
    kern K w l = (w - (l : ℂ))⁻¹ := by
  simp [kern, h]

lemma kern_mem {K : Set ℂ} (w : ℂ) : kern K w ∈ ratSub K := by
  by_cases h : w ∉ K
  · refine ⟨1, Polynomial.C w - Polynomial.X, fun z hz => ?_, fun z => ?_⟩
    · simp only [eval_sub, eval_C, eval_X] at hz
      exact h (by rw [sub_eq_zero.1 hz]; exact z.2)
    · rw [kern_apply h]; simp
  · simp only [kern, h, not_false_eq_true, dite_false]
    exact (ratSub K).zero_mem

lemma kern_dist_le {K : Set ℂ} [CompactSpace K] {d : ℝ} (hd : 0 < d) {z w : ℂ}
    (hz : ∀ l ∈ K, d ≤ ‖z - l‖) (hw : ∀ l ∈ K, d ≤ ‖w - l‖) :
    ‖kern K z - kern K w‖ ≤ ‖z - w‖ / d ^ 2 := by
  have hzK : z ∉ K := fun h => by simpa using (hz z h).trans_lt' hd
  have hwK : w ∉ K := fun h => by simpa using (hw w h).trans_lt' hd
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun l => ?_
  rw [ContinuousMap.sub_apply, kern_apply hzK, kern_apply hwK]
  have h1 := hz l l.2
  have h2 := hw l l.2
  have hz0 : z - (l : ℂ) ≠ 0 := norm_pos_iff.1 (hd.trans_le h1)
  have hw0 : w - (l : ℂ) ≠ 0 := norm_pos_iff.1 (hd.trans_le h2)
  have : (z - (l : ℂ))⁻¹ - (w - (l : ℂ))⁻¹ = (w - z) / ((z - l) * (w - l)) := by
    field_simp; ring
  rw [this, norm_div, norm_mul, norm_sub_rev]
  have : d ^ 2 ≤ ‖z - (l : ℂ)‖ * ‖w - (l : ℂ)‖ := by rw [sq]; exact mul_le_mul h1 h2 hd.le (norm_nonneg _)
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) this

lemma kern_continuousOn {K S : Set ℂ} [CompactSpace K] {d : ℝ} (hd : 0 < d)
    (hS : ∀ z ∈ S, ∀ l ∈ K, d ≤ ‖z - l‖) : ContinuousOn (kern K) S := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hb : ∀ w ∈ S, dist (kern K w) (kern K z) ≤ dist w z / d ^ 2 := by
    intro w hw
    rw [dist_eq_norm, dist_eq_norm]
    exact kern_dist_le hd (hS w hw) (hS z hz)
  have hlim : Filter.Tendsto (fun w => dist w z / d ^ 2) (nhdsWithin z S) (nhds 0) := by
    have : Filter.Tendsto (fun w : ℂ => dist w z / d ^ 2) (nhds z) (nhds (dist z z / d ^ 2)) :=
      ((continuous_id.dist continuous_const).div_const _).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
    (eventually_nhdsWithin_of_forall hb) hlim

end TuriMath.HartogsRosenthal
