import Mathlib

namespace TuriMath.HartogsRosenthal

open Set

/-- Restrictions to `K` of `C¹` functions `ℂ → ℂ`, as a star subalgebra of `C(K, ℂ)`. -/
def smoothSub (K : Set ℂ) : StarSubalgebra ℂ C(K, ℂ) where
  carrier := {g | ∃ h : ℂ → ℂ, ContDiff ℝ 1 h ∧ ∀ z : K, g z = h z}
  mul_mem' := by
    rintro f g ⟨h₁, d₁, e₁⟩ ⟨h₂, d₂, e₂⟩
    exact ⟨fun z => h₁ z * h₂ z, d₁.mul d₂, fun z => by simp [e₁, e₂]⟩
  add_mem' := by
    rintro f g ⟨h₁, d₁, e₁⟩ ⟨h₂, d₂, e₂⟩
    exact ⟨fun z => h₁ z + h₂ z, d₁.add d₂, fun z => by simp [e₁, e₂]⟩
  algebraMap_mem' c := ⟨fun _ => c, contDiff_const, fun z => by simp⟩
  star_mem' := by
    rintro f ⟨h, d, e⟩
    exact ⟨fun z => star (h z), (Complex.conjCLE.contDiff).comp d, fun z => by simp [e]⟩

lemma smoothSub_dense (K : Set ℂ) [CompactSpace K] :
    (smoothSub K).topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  refine ⟨_, ⟨(ContinuousMap.restrict K (ContinuousMap.id ℂ)), ?_, rfl⟩, ?_⟩
  · exact ⟨fun z => z, contDiff_id, fun z => rfl⟩
  · simpa [Subtype.ext_iff] using hxy

lemma exists_smooth_approx (K : Set ℂ) [CompactSpace K] (g : C(K, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℂ → ℂ, ContDiff ℝ 1 h ∧ ∀ z : K, ‖g z - h z‖ < ε := by
  have : g ∈ (smoothSub K).topologicalClosure := by rw [smoothSub_dense]; trivial
  have h2 : g ∈ closure ((smoothSub K : Set C(K, ℂ))) := by
    exact this
  obtain ⟨g', ⟨h, hd, he⟩, hg⟩ := Metric.mem_closure_iff.1 h2 ε hε
  refine ⟨h, hd, fun z => ?_⟩
  have := ContinuousMap.norm_coe_le_norm (g - g') z
  rw [dist_eq_norm] at hg
  simp only [ContinuousMap.sub_apply, he] at this
  exact lt_of_le_of_lt this hg

end TuriMath.HartogsRosenthal
