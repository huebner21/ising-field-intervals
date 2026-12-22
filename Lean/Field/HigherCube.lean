import Field.HigherIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The normalized momentum cube has radial density d t^(d-1) in the
supremum norm. The polar formula uses this norm throughout. -/

namespace FieldInterval.Higher
noncomputable section

open Real MeasureTheory Set Metric

/-- Normalized Lebesgue measure on the actual cube [-π,π]^d. -/
def cubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  ENNReal.ofReal (((2*π)^d)⁻¹) •
    (volume.restrict (closedBall (0 : Fin d → ℝ) π))

theorem cube_domain {d : ℕ} (hd : 0 < d) :
    ∀ᵐ k ∂cubeMeasure d, (∀ i, |k i| ≤ π) ∧ 0 < cubeRadius k := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (volume.ae_ne (0 : Fin d → ℝ))] with k hk hne
  constructor
  · intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm k i).trans (mem_closedBall_zero_iff.mp hk)
  · exact div_pos (norm_pos_iff.mpr hne) Real.pi_pos

private theorem unit_cube_volume (d : ℕ) :
    volume.real (ball (0 : Fin d → ℝ) 1) = 2^d := by
  rw [Measure.real, Real.volume_pi_ball _ zero_lt_one, Fintype.card_fin, mul_one,
    ENNReal.toReal_ofReal (by positivity)]

/-- Use the dimension and unit-ball volume for the supremum norm. -/
theorem cube_polar {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) :
    (∫ k : Fin d → ℝ in closedBall 0 π, f ‖k‖) =
    (d:ℝ) * 2^d * ∫ r in (0:ℝ)..π, r^(d-1) * f r := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have he : (closedBall (0 : Fin d → ℝ) π).indicator (fun k => f ‖k‖) =
      fun k => (Iic π).indicator f ‖k‖ := by
    ext k
    simp [Set.indicator]
  have he' : (fun r : ℝ => r^(d-1) * (Iic π).indicator f r) =
      (Iic π).indicator (fun r => r^(d-1) * f r) := by
    ext r
    by_cases hr : r ∈ Iic π <;> simp [hr]
  rw [← integral_indicator measurableSet_closedBall, he, integral_fun_norm_addHaar,
    Module.finrank_pi, Fintype.card_fin, unit_cube_volume]
  simp only [smul_eq_mul, nsmul_eq_mul]
  rw [he', setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    intervalIntegral.integral_of_le Real.pi_pos.le, mul_assoc]

theorem cube_rescale {d : ℕ} (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ r in (0:ℝ)..π, r^(d-1) * g (r/π)) =
    π^d * ∫ t in (0:ℝ)..1, t^(d-1) * g t := by
  have he : (fun r : ℝ => r^(d-1) * g (r/π)) =
      (fun r : ℝ => π^(d-1) * ((r/π)^(d-1) * g (r/π))) := by
    ext r
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => t^(d-1) * g t) Real.pi_pos.ne',
    zero_div, div_self Real.pi_pos.ne', smul_eq_mul, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hd]

theorem cube_distribution {d : ℕ} (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ k, g (cubeRadius k) ∂cubeMeasure d) =
    ∫ t in (0:ℝ)..1, (d:ℝ) * t^(d-1) * g t := by
  unfold cubeMeasure cubeRadius
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    cube_polar hd (fun t => g (t/π)), cube_rescale hd]
  simp_rw [mul_assoc (d:ℝ)]
  rw [intervalIntegral.integral_const_mul, mul_pow]
  field_simp

theorem cube_input {d : ℕ} (hd : 0 < d) : CubeInput (cubeMeasure d) := by
  refine ⟨cube_domain hd, fun g hg => ⟨?_, cube_distribution hd g⟩⟩
  have hc : Continuous (fun k : Fin d → ℝ => g (cubeRadius k)) :=
    hg.comp (continuous_norm.div_const π)
  have hi : IntegrableOn (fun k : Fin d → ℝ => g (cubeRadius k)) (closedBall 0 π) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact hi.integrable.smul_measure ENNReal.ofReal_ne_top

/-- The distribution function in the paper, including both endpoints. -/
theorem cube_cdf (d : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (cubeMeasure d).real {k | cubeRadius k ≤ u} = u^d := by
  have he : {k : Fin d → ℝ | cubeRadius k ≤ u} = closedBall 0 (u*π) := by
    ext k
    rw [mem_setOf, cubeRadius, div_le_iff₀ Real.pi_pos, mem_closedBall_zero_iff]
  have hs : closedBall (0 : Fin d → ℝ) (u*π) ⊆ closedBall 0 π :=
    closedBall_subset_closedBall (mul_le_of_le_one_left Real.pi_pos.le hu')
  rw [he, cubeMeasure, Measure.real, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_closedBall, inter_eq_left.mpr hs,
    Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    show 2 * (u*π) = u*(2*π) by ring, mul_pow u]
  field_simp

/-- Instantiation for the normalized cube. No distribution or bubble
estimate is part of the hypotheses. -/
theorem higher_from_cube {d L : ℕ} (hd : 4 ≤ d) (hL : 0 < L)
    {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (hstart : c ∈ Icc (K (y₀ d)) (K (1/3)))
    (hordered : ∀ y ∈ Icc (1/3) (y₀ d), c < K y →
      0 ≤ M (K y) ∧ 1 - (c/K y)^2 ≤ M (K y)^2 ∧ M (K y) ≤ (U y : ℝ))
    (hFourier : SubcriticalInput (cubeMeasure d) c X)
    (hsub : ∀ y ∈ Icc (1/3) (y₀ d), K y < c →
      (U y : ℝ) ≤ (1.3801/L)*X (K y)) :
    let I := FieldInterval.Higher.interval d L (constant d) U
    c ∈ Icc I.1 I.2 ∧
      I.2 - I.1 ≤ (4+6*constant d)*(weight d L / L) ^ (2/3:ℝ) :=
  higher_from_fourier hd hL hstart hordered (cube_input (by omega)) hFourier hsub

end
end FieldInterval.Higher
