import Field.Dispersion
import Field.Susceptibility
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Evaluation of the two radial integrals in the cubic Fourier estimate.
Spherical domination of the cube by the enclosing ball remains an analytic input. -/

namespace FieldInterval
noncomputable section

open Real

/-- Radius at which x = 1/(t r²). -/
def cutoff (t x : ℝ) : ℝ := (√t * √x)⁻¹

theorem cutoff_sq {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    cutoff t x ^ 2 = (t*x)⁻¹ := by
  unfold cutoff
  rw [inv_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hx.le]

/-- After multiplying by the radial Jacobian r² the two parts have powers 2 and −2. -/
def radial (t x R : ℝ) :=
  ((∫ r in (0:ℝ)..cutoff t x, x^2 * r^2) +
    (∫ r in cutoff t x..R, (t^2)⁻¹ * r^(-2:ℤ))) / (2*π^2)

theorem radial_bound {t x R : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hR : cutoff t x ≤ R) :
    radial t x R ≤ 2*√x/(3*π^2*t*√t) := by
  have hc : 0 < cutoff t x := by unfold cutoff; positivity
  have hp := hc.trans_le hR
  have hn : (0:ℝ) ∉ Set.uIcc (cutoff t x) R := by
    rw [Set.uIcc_of_le hR]
    exact fun h => hc.not_ge h.1
  have he : (∫ r in cutoff t x..R, r^(-2:ℤ)) = (cutoff t x)⁻¹ - R⁻¹ := by
    rw [integral_zpow (Or.inr ⟨by norm_num,hn⟩)]
    norm_num
    ring
  unfold radial
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, he]
  norm_num
  have hi : (cutoff t x)⁻¹ - R⁻¹ ≤ (cutoff t x)⁻¹ := sub_le_self _ (by positivity)
  have hc3 : cutoff t x ^ 3 = (t*x)⁻¹ * cutoff t x := by
    rw [pow_succ, cutoff_sq ht hx]
  rw [hc3]
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hi (show 0 ≤ (t^2)⁻¹ by positivity)) _)
      (by positivity))
  unfold cutoff
  rw [inv_inv]
  field_simp
  nlinarith only [Real.sq_sqrt ht.le, Real.sq_sqrt hx.le]
