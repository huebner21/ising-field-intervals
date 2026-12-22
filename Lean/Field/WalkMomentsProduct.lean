import Field.WalkMoments
namespace FieldInterval.Walk
noncomputable section
open Real MeasureTheory Set
def box : Set Momentum := Set.univ.pi (fun _ => Icc (-π) π)
def cubeLaw : Measure Momentum := normalizedVolume.restrict box

theorem cube_mixed (a b c : ℕ) :
    (∫ k, coord 0 k ^ a * coord 1 k ^ b * coord 2 k ^ c ∂cubeLaw) =
      axis a * axis b * axis c := by
  let d : Fin 3 → ℕ := ![a,b,c]
  have h := integral_fintype_prod_eq_prod (ι := Fin 3) (E := fun _ => ℝ)
    (μ := fun _ => volume.restrict (Icc (-π) π))
    (fun i t => (2 * cos t) ^ (d i))
  simp only [Fin.prod_univ_succ,d,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,
    Finset.prod_empty,mul_one,← mul_assoc] at h
  unfold cubeLaw normalizedVolume box coord
  rw [Measure.restrict_smul,integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  change ((2*π)^3)⁻¹ * (∫ k, (2*cos (k 0))^a*(2*cos (k 1))^b*(2*cos (k 2))^c
    ∂((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict _)) = _
  rw [Measure.restrict_pi_pi]
  erw [h]
  unfold axis
  simp_rw [intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    integral_Icc_eq_integral_Ioc,mul_pow, integral_const_mul]
  ring

instance cube_probability : IsProbabilityMeasure cubeLaw := by
  constructor
  unfold cubeLaw normalizedVolume box
  rw [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (((2*π)^3)⁻¹) *
    (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) (Set.univ.pi (fun _ => Icc (-π) π)) = 1
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc,Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show π - -π = 2*π by ring, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem cube_unique {μ : Measure Momentum} [IsProbabilityMeasure μ] (hd : μ ≤ normalizedVolume)
    (hk : ∀ᵐ k ∂μ, ∀ i, |k i| ≤ π) : μ = cubeLaw := by
  have he : ∀ᵐ k ∂μ, k ∈ box := by
    filter_upwards [hk] with k h
    exact fun i _ => abs_le.mp (h i)
  have hl := Measure.restrict_mono (Subset.refl box) hd
  rw [Measure.restrict_eq_self_of_ae_mem he] at hl
  exact Measure.eq_of_le_of_measure_univ_eq hl (by simp)

end
end FieldInterval.Walk
