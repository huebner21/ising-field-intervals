import Field.Moments

/-! A bounded magnetization improves the linear comparison for two moments. -/
namespace FieldInterval.BoundedExample
open MeasureTheory Set

theorem secant {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    R (1/3) x ≤ (1 + 8*x)/3 := by
  apply (div_le_iff₀ (denom_pos (w := 1/3) (by norm_num) (by norm_num) hx.2)).mpr
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem improved_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (hb : (∫ x, R (1/3) x ∂μ) ≤ 1) :
    (∫ x, R (1/3) x ∂μ) ≤ ∫ x, (2 + 4*x)/3 ∂μ := by
  have hx : Integrable (fun x : ℝ => x) μ := by
    simpa using power_integrable hs 1
  have hp : Integrable (fun x : ℝ => (1 + 8*x)/3) μ :=
    ((integrable_const (1 : ℝ)).add (hx.const_mul 8)).div_const 3
  have hr : Integrable (R (1/3)) μ := by
    have hmeas : Measurable (R (1/3)) := by unfold R; fun_prop
    apply hp.mono' hmeas.aestronglyMeasurable
    filter_upwards [hs] with x h
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R (1/3) x from
      div_nonneg (by norm_num) (denom_pos (by norm_num) (by norm_num) h.2).le)]
    exact secant h
  have hm := integral_mono_ae hr hp (hs.mono fun _ h => secant h)
  have he : (fun x : ℝ => (2 + 4*x)/3) = fun x => (1 + (1 + 8*x)/3)/2 := by
    funext x
    ring
  rw [he, integral_div, integral_add (integrable_const _) hp, integral_const]
  simp only [probReal_univ, one_smul]
  linarith

theorem improved_upper (x : ℝ) :
    (1-x) * ((2 + 4*x)/3) ≤ 3/4 ∧ (3 : ℝ)/4 < 27/32 := by
  constructor
  · nlinarith [sq_nonneg (4*x-1)]
  · norm_num

end FieldInterval.BoundedExample
