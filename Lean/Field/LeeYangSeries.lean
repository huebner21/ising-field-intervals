import Field.LeeYang
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The convergent high-field expansion of a folded law -/
noncomputable section
namespace FieldInterval.LeeYang
open Real MeasureTheory Filter Set Topology

variable {m : ℝ → ℝ} {a : ℕ → ℝ} {μ : Measure ℝ} {u : ℝ}

/-- The limiting coefficients give an actual convergent series for every
strictly positive finite field. -/
theorem Law.series (hl : Law m a μ) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => a j * (1-u^2)^j) (m u / u) := by
  letI := hl.prob
  let s := 1-u^2
  have hp := hu.1
  have hu' := hu.2
  have hs : 0 ≤ s := by unfold s; nlinarith
  have ht : s < 1 := by unfold s; nlinarith
  let F (i : ℕ) (x : ℝ) := x^i * s^i
  have hb (i : ℕ) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ s^i := by
    filter_upwards [hl.support] with x hx
    unfold F; rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 i) (pow_nonneg hs i))]
    exact mul_le_of_le_one_left (pow_nonneg hs _) (pow_le_one₀ hx.1 hx.2)
  have hi (i : ℕ) : Integrable (F i) μ := by
    apply Integrable.of_bound _ (s^i) (hb i)
    unfold F
    exact ((continuous_id.pow i).mul continuous_const).aestronglyMeasurable
  have hm : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      (hasSum_geometric_of_lt_one hs ht).summable
    intro i
    simpa using integral_mono_ae (hi i).norm (integrable_const _) (hb i)
  have he : (∫ x, ∑' i, F i x ∂μ) = m u / u := by
    rw [hl.field u hu, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hl.support] with x hx
    have H := hasSum_geometric_of_lt_one (mul_nonneg hs hx.1)
      (by unfold s; linarith [denom_pos hp hu'.le hx.2] : s*x < 1)
    rw [R, div_eq_mul_inv u, mul_comm u, mul_div_cancel_right₀ _ hp.ne']
    exact (H.congr_fun (g := fun j => F j x) (fun j => by
      unfold F; rw [mul_pow,mul_comm])).tsum_eq
  have H := hasSum_integral_of_summable_integral_norm hi hm
  rw [he] at H
  exact H.congr_fun (fun i => by rw [hl.moments]; simp only [F,s,integral_mul_const])

end FieldInterval.LeeYang
