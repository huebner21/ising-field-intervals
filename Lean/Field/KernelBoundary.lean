import Field.Kernel
import Alternation

/-! # Divided differences at the endpoint in the threshold case -/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real Filter Topology

variable {L : ℕ} {w : ℝ} {Q E : ℝ[X]}

def AdmissibleAt (w : ℝ) (Q : ℝ[X]) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, w / v w x ≤ Q.eval x ∧ (1-x)*Q.eval x ≤ w

theorem admissible_zero (hf : AdmissibleAt w Q) : Q.eval 0 = w := by
  obtain ⟨hl,hu⟩ := hf 0 ⟨le_rfl, zero_le_one⟩
  simp [v] at hl hu
  exact le_antisymm hu hl

theorem cost_at (ha : (L:ℝ) * arcsin w = π/2) : cost L w = w := by
  simp [cost, ha]

theorem Valid.squares (h : Valid L w) (ha : (L:ℝ) * arcsin w = π/2)
    (x r : ℝ) (hr : v w x = sin r ^ 2) :
    A L w r ^ 2 = w^2 * x * sin (L*r)^2 ∧ B L w r ^ 2 = w^2 * x * cos (L*r)^2 := by
  have hc : cos r ^ 2 = (1-w^2)*x := by
    unfold v at hr; linarith [sin_sq_add_cos_sq r]
  have hb : (β L w * cos r)^2 = w^2*x := by
    rw [mul_pow, β, div_pow, h.w_cos, hc, ha, sin_pi_div_two, mul_one]
    have hs := h.spos
    field_simp
  have he : α L w = 0 := by rw [α, ha, cos_pi_div_two]
  simp only [A, B, he, zero_mul, zero_add, zero_sub, neg_sq]
  constructor <;> rw [mul_pow, hb]

def ray (w x : ℝ) := arcsin (√(v w x))

theorem Valid.ray_eq (h : Valid L w) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    v w x = sin (ray w x) ^ 2 := by
  have hv := h.v_pos hx.2
  have hv1 : v w x ≤ 1 := sub_le_self _ (mul_nonneg h.spos.le hx.1)
  unfold ray
  rw [sin_arcsin (by linarith [Real.sqrt_nonneg (v w x)]) (Real.sqrt_le_one.mpr hv1),
      Real.sq_sqrt hv.le]

theorem Valid.divided_estimate (h : Valid L w) (ha : (L:ℝ) * arcsin w = π/2)
    (hf : AdmissibleAt w Q) (he : majorant L w - Q = X * E)
    {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    -(w^3 * sin (L * ray w x)^2) ≤ (1-x) * v w x * E.eval x ∧
    (1-x) * v w x * E.eval x ≤ w^3 * cos (L * ray w x)^2 := by
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
  obtain ⟨hl,hu⟩ := hf x hx'
  rw [div_le_iff₀ (h.v_pos hx.2)] at hl
  have hr := h.ray_eq hx'
  obtain ⟨hA,hB⟩ := h.squares ha x _ hr
  have h1 := h.upper_slack x _ hr
  have h2 := h.lower_slack x _ hr
  rw [cost_at ha, hA] at h1
  rw [cost_at ha, hB] at h2
  have H := congrArg (fun p : ℝ[X] => p.eval x) he
  simp only [eval_sub, eval_mul, eval_X] at H
  constructor
  · apply le_of_mul_le_mul_left _ hx.1
    have hu₂ := mul_le_mul_of_nonneg_left hu (h.v_pos hx.2).le
    linear_combination h1 + (1-x) * v w x * H + hu₂
  · apply le_of_mul_le_mul_left _ hx.1
    have hl₂ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx.2)
    linear_combination h2 - (1-x) * v w x * H + hl₂

theorem Valid.divided_boundary (h : Valid L w) (ha : (L:ℝ) * arcsin w = π/2)
    (hf : AdmissibleAt w Q) (he : majorant L w - Q = X * E) :
    -(w^3 * sin (L * (π/2))^2) ≤ E.eval 0 ∧
    E.eval 0 ≤ w^3 * cos (L * (π/2))^2 := by
  have hr : Continuous (ray w) := by unfold ray v; fun_prop
  have hc : Continuous (fun x => (1-x) * v w x * E.eval x) := by
    have hc' : Continuous (fun x => E.eval x) := E.differentiable.continuous
    unfold v
    exact (continuous_const.sub continuous_id).mul
      (continuous_const.sub (continuous_const.mul continuous_id)) |>.mul hc'
  have hl : Continuous (fun x => -(w^3 * sin (L * ray w x)^2)) := by fun_prop
  have hu : Continuous (fun x => w^3 * cos (L * ray w x)^2) := by fun_prop
  have ht (f : ℝ → ℝ) (hc : Continuous f) : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
    hc.continuousWithinAt.tendsto
  have hlo := le_of_tendsto_of_tendsto (ht _ hl) (ht _ hc)
    (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx using
      (h.divided_estimate ha hf he hx).1)
  have hup := le_of_tendsto_of_tendsto (ht _ hc) (ht _ hu)
    (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx using
      (h.divided_estimate ha hf he hx).2)
  simpa [ray, v] using And.intro hlo hup

end FieldInterval.Kernel
