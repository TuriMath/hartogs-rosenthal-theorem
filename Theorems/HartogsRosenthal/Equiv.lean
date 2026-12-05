import Theorems.HartogsRosenthal.A
import Theorems.HartogsRosenthal.B

namespace TuriMath.HartogsRosenthal

open MeasureTheory

/-- Planar measure on `ℂ` agrees with the measure of the image in `ℝ × ℝ`. -/
lemma volume_image_eq (K : Set ℂ) :
    volume (Complex.equivRealProd '' K) = volume K := by
  have h := (Complex.volume_preserving_equiv_real_prod).symm
  have himg : Complex.equivRealProd '' K = Complex.measurableEquivRealProd.symm ⁻¹' K := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : Complex.equivRealProdCLM.symm (y.re, y.im) = y := Complex.ext (by simp) (by simp)
      simpa [Complex.measurableEquivRealProd, this] using hy
    · intro hx; exact ⟨_, hx, by simp [Complex.measurableEquivRealProd]⟩
  rw [himg]
  exact h.measure_preimage_equiv K

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h K hK hμ f hf ε hε
    exact h K hK (by rwa [volume_image_eq] at hμ) f hf ε hε
  · intro h K hK hμ f hf ε hε
    exact h K hK (by rwa [volume_image_eq]) f hf ε hε

end TuriMath.HartogsRosenthal
