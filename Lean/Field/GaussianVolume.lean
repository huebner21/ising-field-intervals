import Field.WalkGeometry
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! Gaussian domination for any measure bounded by normalized volume on ℝ³. -/

namespace FieldInterval.Walk
noncomputable section

open Real MeasureTheory

def normalizedVolume : Measure Momentum :=
  ENNReal.ofReal (((2*π)^3)⁻¹) • (volume : Measure Momentum)

theorem heat_eq_product (u : ℝ) :
    heat u = (fun k : Momentum => ∏ i, exp (-u*(k i)^2)) := by
  ext k
  unfold heat radiusSq
  rw [Finset.mul_sum, Real.exp_sum]

theorem integrable_volume {u : ℝ} (hu : 0 < u) : Integrable (heat u) (volume : Measure Momentum) := by
  rw [heat_eq_product]
  exact Integrable.fintype_prod (ι := Fin 3) (μ := fun _ => volume)
    (f := fun (_ : Fin 3) (t : ℝ) => exp (-u*t^2)) (fun _ => integrable_exp_neg_mul_sq hu)

theorem integral_heat_volume (u : ℝ) : ∫ k, heat u k = (√(π/u))^3 := by
  rw [heat_eq_product]
  have h := integral_fintype_prod_volume_eq_pow (ι := Fin 3) (fun t : ℝ => exp (-u*t^2))
  rw [Fintype.card_fin, integral_gaussian] at h
  exact h

theorem heat_bound {μ : Measure Momentum} (hμ : μ ≤ normalizedVolume)
    (u : ℝ) (hu : 0 < u) :
    (∫ k, heat u k ∂μ) ≤ (1/(4*π*u))^(3/2:ℝ) := by
  have hint : Integrable (heat u) normalizedVolume :=
    (integrable_volume hu).smul_measure ENNReal.ofReal_ne_top
  have hn : 0 ≤ᵐ[normalizedVolume] heat u :=
    Filter.Eventually.of_forall fun k => (Real.exp_pos _).le
  apply (integral_mono_measure hμ hn hint).trans
  unfold normalizedVolume
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_heat_volume]
  have hu' : 0 < π/u := by positivity
  have he : √(1/(4*π*u)) = √(π/u) / (2*π) := by
    have hh : 1/(4*π*u) = (π/u) / (2*π)^2 := by field_simp; ring
    rw [hh, Real.sqrt_div hu'.le, Real.sqrt_sq (by positivity)]
  have hpow : (1/(4*π*u))^(3/2:ℝ) = √(1/(4*π*u))^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [hpow, he, div_pow, div_eq_inv_mul _ ((2*π)^3)]

/-- Reflection of even wave moments and containment in the cube suffice. -/
theorem of_volume {μ : Measure Momentum} (hμ : μ ≤ normalizedVolume)
    (hk : ∀ᵐ k ∂μ, ∀ i, |k i| ≤ π)
    (href : ∀ n : ℕ, 0 < n → returnProb n = 2 * ∫ k, positiveWave k ^ (2*n) ∂μ) :
    WalkInput μ :=
  ⟨hk, href, heat_bound hμ⟩

end
end FieldInterval.Walk
