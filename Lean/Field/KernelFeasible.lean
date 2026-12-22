import Field.KernelSlack
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The polynomial majorant, including contact at the pole x = 1 -/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real Filter

variable {L : ℕ} {w : ℝ}

/-- The cleared lower slack is nonnegative for every angle, hence has a
stationary point at the first contact. The derivative of the factor
1−x is nonzero there, preserving contact when that factor is removed. -/
theorem Valid.first_contact (h : Valid L w) :
    (majorant L w).eval 1 = w / v w 1 := by
  let G (r : ℝ) := sin r ^ 2 * (majorant L w).eval (point w r) - w
  have H : IsLocalMin (fun r => (1 - point w r) * G r) (arcsin w) := by
    refine Filter.Eventually.of_forall (fun r => ?_)
    change (1 - point w (arcsin w)) * G (arcsin w) ≤ (1 - point w r) * G r
    rw [h.point_at, sub_self, zero_mul]
    unfold G
    rw [← h.v_point r, h.lower_slack _ r (h.v_point r)]
    exact mul_nonneg h.cost_pos.le (sq_nonneg _)
  have hp : HasDerivAt (point w) (-2 * cos (arcsin w) * w / (1 - w^2)) (arcsin w) := by
    have H' := ((Real.hasDerivAt_cos (arcsin w)).fun_pow 2).div_const (1 - w^2)
    norm_num [h.w_sin] at H'
    convert H' using 1
    ring
  have hd : DifferentiableAt ℝ G (arcsin w) :=
    (((Real.hasDerivAt_sin _).differentiableAt.pow 2).mul
      ((majorant L w).differentiableAt.comp _ hp.differentiableAt)).sub_const w
  have he := H.hasDerivAt_eq_zero ((hp.const_sub 1).mul hd.hasDerivAt)
  have hn : -(-2 * cos (arcsin w) * w / (1 - w^2)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) h.cos_pos.ne') h.hw.ne') h.spos.ne')
  simp only [h.point_at, sub_self, zero_mul, add_zero] at he
  have hg := (mul_eq_zero.mp he).resolve_left hn
  unfold G at hg
  rw [h.point_at, h.w_sin] at hg
  apply (eq_div_iff (h.v_pos (le_refl 1)).ne').mpr
  rw [show v w 1 = w^2 by unfold v; ring]
  nlinarith

theorem Valid.lower_eq (h : Valid L w) {x r : ℝ} (hx : x ≤ 1) (hr : v w x = sin r ^ 2)
    (hb : B L w r = 0) : (majorant L w).eval x = w / v w x := by
  rcases hx.eq_or_lt with rfl | hx
  · exact h.first_contact
  have H := h.lower_slack x r hr
  rw [hb, zero_pow (by decide : 2 ≠ 0), mul_zero] at H
  have he := (mul_eq_zero.mp H).resolve_left (sub_pos.mpr hx).ne'
  apply (eq_div_iff (h.v_pos hx.le).ne').mpr
  rw [mul_comm]; exact sub_eq_zero.mp he

theorem Valid.upper_eq (h : Valid L w) {x r : ℝ} (hx : x ≤ 1) (hr : v w x = sin r ^ 2)
    (ha : A L w r = 0) : (1-x) * (majorant L w).eval x = cost L w := by
  have H := h.upper_slack x r hr
  rw [ha, zero_pow (by decide : 2 ≠ 0), mul_zero] at H
  exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (h.v_pos hx).ne')).symm

theorem Valid.bounds (h : Valid L w) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    w / v w x ≤ (majorant L w).eval x ∧ (1-x) * (majorant L w).eval x ≤ cost L w := by
  have hv := h.v_pos hx.2
  have hv1 : v w x ≤ 1 := sub_le_self _ (mul_nonneg h.spos.le hx.1)
  let r := arcsin (√(v w x))
  have hr : v w x = sin r ^ 2 := by
    unfold r
    rw [sin_arcsin (by linarith [Real.sqrt_nonneg (v w x)]) (Real.sqrt_le_one.mpr hv1),
        Real.sq_sqrt hv.le]
  constructor
  · rcases hx.2.eq_or_lt with he | he
    · rw [he, h.first_contact]
    have hn : 0 ≤ (1-x) * (v w x * (majorant L w).eval x - w) := by
      rw [h.lower_slack x r hr]
      exact mul_nonneg h.cost_pos.le (sq_nonneg _)
    rw [div_le_iff₀ hv, mul_comm]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (sub_pos.mpr he))
  · have hn : 0 ≤ v w x * (cost L w - (1-x) * (majorant L w).eval x) := by
      rw [h.upper_slack x r hr]
      exact mul_nonneg h.cost_pos.le (sq_nonneg _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hv)

/-- Theorem 2, existence through and including the threshold. -/
theorem feasible (hL : 2 ≤ L) (hw : 0 < w) (hu : w < 1)
    (ha : (L:ℝ) * Real.arcsin w ≤ π/2) :
    (majorant L w).natDegree < L ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
      w / (1 - (1 - w^2)*x) ≤ (majorant L w).eval x ∧
      (1-x)*(majorant L w).eval x ≤ cost L w :=
  ⟨majorant_degree hL w, fun _ hx => (Valid.mk hL hw hu ha).bounds hx⟩

end FieldInterval.Kernel
