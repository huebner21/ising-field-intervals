import Field.KernelPolynomial

/-! # Exact upper and lower slack identities for the Ising kernel -/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real

structure Valid (L : ℕ) (w : ℝ) : Prop where
  hL : 2 ≤ L
  hw : 0 < w
  hu : w < 1
  ha : (L : ℝ) * arcsin w ≤ π/2

variable {L : ℕ} {w : ℝ}

theorem Valid.spos (h : Valid L w) : 0 < 1-w^2 := by nlinarith [h.hw, h.hu]

theorem Valid.w_sin (h : Valid L w) : sin (arcsin w) = w :=
  sin_arcsin (by linarith [h.hw]) h.hu.le

theorem Valid.w_cos (h : Valid L w) : cos (arcsin w) ^ 2 = 1 - w^2 := by
  have H := sin_sq_add_cos_sq (arcsin w)
  rw [h.w_sin] at H
  linarith

theorem Valid.cos_pos (h : Valid L w) : 0 < cos (arcsin w) :=
  cos_pos_of_mem_Ioo ⟨by linarith [arcsin_pos.mpr h.hw, pi_pos], arcsin_lt_pi_div_two.mpr h.hu⟩

theorem Valid.angle_pos (h : Valid L w) : 0 < (L : ℝ) * arcsin w :=
  mul_pos (by exact_mod_cast (show 0 < L by have := h.hL; omega)) (arcsin_pos.mpr h.hw)

theorem Valid.sin_pos (h : Valid L w) : 0 < sin (L * arcsin w) :=
  sin_pos_of_pos_of_lt_pi h.angle_pos (by linarith [h.ha, pi_pos])

theorem Valid.cost_pos (h : Valid L w) : 0 < cost L w :=
  div_pos h.hw (pow_pos h.sin_pos _)

theorem Valid.beta_pos (h : Valid L w) : 0 < β L w :=
  div_pos (mul_pos h.hw h.sin_pos) h.cos_pos

theorem Valid.A_at (h : Valid L w) : A L w (arcsin w) = w := by
  rw [A, β, α, div_mul_cancel₀ _ h.cos_pos.ne', h.w_sin]
  linear_combination w * sin_sq_add_cos_sq (L * arcsin w)

theorem Valid.B_at (h : Valid L w) : B L w (arcsin w) = 0 := by
  rw [B, β, α, div_mul_cancel₀ _ h.cos_pos.ne', h.w_sin]; ring

theorem Valid.F_at (h : Valid L w) : (F L w).eval 1 = 1 := by
  have he : v w 1 = w^2 := by unfold v; ring
  have H := F_eval h.hL w 1 (arcsin w) (by rw [h.w_sin, he])
  rw [he, h.A_at] at H
  exact (mul_left_cancel₀ (pow_pos h.hw 2).ne' (H.trans (mul_one _).symm))

theorem Valid.poly_eq (h : Valid L w) (x : ℝ) :
    (1-x) * (majorant L w).eval x = cost L w * (1 - (F L w).eval x) := by
  have hp : (X - C 1) * ((F L w-1) /ₘ (X - C 1)) = F L w-1 :=
    mul_divByMonic_eq_iff_isRoot.mpr (by rw [IsRoot, eval_sub, h.F_at, eval_one, sub_self])
  have he := congrArg (fun p : ℝ[X] => p.eval x) hp
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at he
  rw [majorant, eval_mul, eval_C]
  linear_combination -cost L w * he

theorem norm_identity (L : ℕ) (w r : ℝ) :
    A L w r ^ 2 + B L w r ^ 2 =
    α L w ^ 2 * sin r ^ 2 + β L w ^ 2 * cos r ^ 2 := by
  unfold A B
  linear_combination (α L w ^ 2 * sin r ^ 2 + β L w ^ 2 * cos r ^ 2)
    * sin_sq_add_cos_sq (L*r)

theorem Valid.norm_eq (h : Valid L w) (x r : ℝ) (hr : v w x = sin r ^ 2) :
    A L w r ^ 2 + B L w r ^ 2 = v w x - sin (L * arcsin w)^2 * (1-x) := by
  have hc : cos r ^ 2 = (1-w^2)*x := by
    unfold v at hr; linarith [sin_sq_add_cos_sq r]
  have hb : β L w ^ 2 * cos r ^ 2 = w^2 * sin (L * arcsin w)^2 * x := by
    rw [β, div_pow, h.w_cos, hc, mul_pow]
    have hs := h.spos
    field_simp
  have ha : α L w ^ 2 = 1 - sin (L * arcsin w)^2 := by
    unfold α; linarith [sin_sq_add_cos_sq (L * arcsin w)]
  rw [norm_identity, ha, hb, ← hr]
  unfold v; ring

theorem Valid.upper_slack (h : Valid L w) (x r : ℝ) (hr : v w x = sin r ^ 2) :
    v w x * (cost L w - (1-x) * (majorant L w).eval x) = cost L w * A L w r ^ 2 := by
  rw [h.poly_eq, ← F_eval h.hL w x r hr]; ring

theorem Valid.lower_slack (h : Valid L w) (x r : ℝ) (hr : v w x = sin r ^ 2) :
    (1-x) * (v w x * (majorant L w).eval x - w) = cost L w * B L w r ^ 2 := by
  have he : cost L w * sin (L * arcsin w)^2 = w := div_mul_cancel₀ _ (pow_pos h.sin_pos 2).ne'
  linear_combination -(h.upper_slack x r hr) - cost L w * (h.norm_eq x r hr) + (1-x) * he

def point (w r : ℝ) := cos r ^ 2 / (1 - w^2)

theorem Valid.v_point (h : Valid L w) (r : ℝ) : v w (point w r) = sin r ^ 2 := by
  rw [v, point, mul_div_cancel₀ _ h.spos.ne']
  linarith [sin_sq_add_cos_sq r]

theorem Valid.point_at (h : Valid L w) : point w (arcsin w) = 1 := by
  rw [point, h.w_cos, div_self h.spos.ne']

theorem Valid.v_pos (h : Valid L w) {x : ℝ} (hx : x ≤ 1) : 0 < v w x := by
  unfold v
  nlinarith [mul_le_mul_of_nonneg_left hx h.spos.le, h.hw]

end FieldInterval.Kernel
