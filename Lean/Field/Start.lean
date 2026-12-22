import Field.Fourier

/-! Derivation of the starting bracket from the high-temperature and Green
estimates. Exact finite summation for the Green input remains in constants.py. -/

namespace FieldInterval
noncomputable section

open Real MeasureTheory

theorem b_lower : (0.2528 : ℝ) < b := by
  rw [b_eq]
  have h := Real.sum_range_le_log_div (x := 7/15) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem path_threshold {t : ℝ} (ht : t < a) : 5*tanh t < 1 := by
  rw [a_eq, show (9/4:ℝ) = (3/2)^2 by norm_num, Real.log_pow] at ht
  push_cast at ht
  have he := Real.exp_lt_exp.mpr (show t+t < log (3/2) by linarith)
  rw [Real.exp_add, Real.exp_log (by norm_num)] at he
  rw [Real.tanh_eq, Real.exp_neg, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have hp := Real.exp_pos t
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [show exp t * (1 * (exp t + (exp t)⁻¹)) = exp t * exp t + 1 by
    rw [one_mul, mul_add, mul_inv_cancel₀ hp.ne']]
  linarith only [he, mul_inv_cancel₀ hp.ne']

/-- If the high-temperature estimate forces the spontaneous magnetization
to be at most a finite multiple of every h>0, it vanishes below a.
Sharpness gives the converse implication needed for the bracket. -/
theorem start_lower {c : ℝ} {M : ℝ → ℝ} (hc : 0 ≤ c)
    (hpath : ∀ t : ℝ, 0 < t → 5*tanh t < 1 →
      ∀ h : ℝ, 0 < h → M t ≤ h * (1 + 6*tanh t / (1-5*tanh t)))
    (hdct : ∀ t, c < t → 0 ≤ M t ∧ 1 - (c/t)^2 ≤ M t ^ 2) : a ≤ c := by
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  obtain ⟨hn,hs⟩ := hdct t ht
  have hp := hc.trans_lt ht
  have hlt : c/t < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hlo : 0 ≤ c/t := div_nonneg hc hp.le
  have hm : 0 < M t := by nlinarith
  let D := 1 + 6*tanh t / (1-5*tanh t)
  have hb : ∀ u, 0 < u → M t ≤ u*D := hpath t hp (path_threshold ht')
  have hd : 0 < D := by linarith [hb 1 one_pos]
  have hsmall := hb (M t/(2*D)) (by positivity)
  have he : M t/(2*D)*D = M t/2 := by field_simp
  linarith

theorem start_upper {μ : Measure Momentum} {c : ℝ} {X : ℝ → ℝ}
    (H : SubcriticalInput μ c X)
    (hint : Integrable (fun k : Momentum => (dispersion k)⁻¹) μ)
    (hgreen : (∫ k, (dispersion k)⁻¹ ∂μ) ≤ 0.2528) : c ≤ b := by
  by_contra! h
  have hb : 1/5 ≤ b := by linarith [b_lower]
  have hp : 0 < b := by linarith
  obtain ⟨_,_,F,_,_,hf⟩ := H.estimates b hb h
  have hpoint : ∀ᵐ k ∂μ, b*F k ≤ (dispersion k)⁻¹ := by
    filter_upwards [hf.infrared] with k hk
    have hu := hk.2.2
    rw [mul_inv, inv_mul_eq_div] at hu
    exact (mul_comm b _).trans_le ((le_div_iff₀ hp).mp hu)
  have he := integral_mono_ae (hf.intF.const_mul b) hint hpoint
  rw [integral_const_mul, hf.normalized, mul_one] at he
  exact b_lower.not_ge (he.trans hgreen)

theorem green_tail_arithmetic {partialSum total : ℝ}
    (hs : partialSum ≤ 0.2502728337)
    (ht : total ≤ partialSum + 0.238/(3*√1000)) : total < 0.2528 := by
  have hq : (31.6:ℝ) ≤ √1000 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hv : 0.238/(3*√1000) < (0.2528:ℝ) - 0.2502728337 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hq]
  linarith only [ht,hs,hv]

end
end FieldInterval
