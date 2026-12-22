import Field.Comparison
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The subcritical folded Lee–Yang law

The magnetization m is indexed by u = tanh h. The input inequality is
the consequence of GHS at physical field h. Fatou's lemma is applied in
the extended nonnegative reals to retain the singularity at the endpoint.
-/
noncomputable section
namespace FieldInterval.LeeYang
open Real MeasureTheory Filter Set Topology

structure Law (m : ℝ → ℝ) (a : ℕ → ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1
  field : ∀ u ∈ Ioo (0:ℝ) 1, m u = ∫ x, R u x ∂μ
  moments : ∀ j : ℕ, a j = ∫ x, x^j ∂μ

variable {m : ℝ → ℝ} {a : ℕ → ℝ} {μ : Measure ℝ} {X h : ℝ}

theorem tanh_mem (hh : 0 < h) : tanh h ∈ Ioo (0:ℝ) 1 := by
  refine ⟨?_, Real.tanh_lt_one _⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos _)

theorem tanh_deriv : HasDerivAt Real.tanh 1 0 := by
  have H := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)
  have he : Real.tanh = Real.sinh / Real.cosh :=
    funext fun _ => Real.tanh_eq_sinh_div_cosh _
  rw [he]; simpa using H

def step (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_limit : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall step_pos⟩

theorem tanh_limit : Tendsto (fun n => tanh (step n)) atTop (𝓝 0) := by
  have H := tanh_deriv.continuousAt.continuousWithinAt.tendsto.comp step_limit
  simpa only [Real.tanh_zero] using H

theorem slope_limit (X : ℝ) :
    Tendsto (fun n => step n * X / tanh (step n)) atTop (𝓝 X) := by
  have H := tanh_deriv.tendsto_slope_zero_right.comp step_limit
  simp only [Function.comp_def, zero_add, tanh_zero, sub_zero, smul_eq_mul] at H
  have H' := (H.inv₀ (by norm_num : (1:ℝ) ≠ 0)).mul_const X
  simp only [inv_one, one_mul] at H'
  exact H'.congr (fun n => by simp [div_eq_mul_inv, mul_comm, mul_assoc])

def K (h x : ℝ) := (1 - (1-tanh h ^ 2)*x)⁻¹

theorem K_meas (h : ℝ) : Measurable (K h) := by unfold K; fun_prop

theorem Law.nonneg (hl : Law m a μ) (hh : 0 < h) : 0 ≤ᵐ[μ] K h := by
  obtain ⟨hp,hu⟩ := tanh_mem hh
  filter_upwards [hl.support] with x hx
  exact (inv_pos.mpr (denom_pos hp hu.le hx.2)).le

theorem Law.integrable (hl : Law m a μ) (hh : 0 < h) : Integrable (K h) μ := by
  letI := hl.prob
  obtain ⟨hp,hu⟩ := tanh_mem hh
  apply Integrable.of_bound (K_meas h).aestronglyMeasurable ((tanh h ^ 2)⁻¹)
  filter_upwards [hl.support,hl.nonneg hh] with x hx hn
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  unfold K; rw [← one_div, ← one_div]; apply one_div_le_one_div_of_le (pow_pos hp 2)
  have hb : 0 ≤ 1 - tanh h ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hx.2 hb]

theorem Law.normalized (hl : Law m a μ) (hghs : ∀ h : ℝ, 0 < h → m (tanh h) ≤ h*X)
    (hh : 0 < h) : (∫ x, K h x ∂μ) ≤ h * X / tanh h := by
  have H := hghs h hh
  rw [hl.field _ (tanh_mem hh)] at H
  simp only [R, div_eq_mul_inv, integral_const_mul] at H
  rw [le_div_iff₀ (tanh_mem hh).1, mul_comm]
  exact H

/-- The extension takes value infinity at x=1 even though real division
would assign zero to the inverse of zero. -/
def singular (x : ℝ) : ENNReal := if x = 1 then ⊤ else ENNReal.ofReal ((1-x)⁻¹)

theorem singular_meas : Measurable singular := by
  exact Measurable.ite (measurableSet_singleton (1:ℝ)) measurable_const
    (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal ((1-x)⁻¹))

theorem singular_limit (x : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (K (step n) x)) atTop (𝓝 (singular x)) := by
  by_cases hx : x = 1
  · subst x
    have hu : Tendsto (fun n => tanh (step n) ^ 2) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using tanh_limit.pow 2,
        Eventually.of_forall fun n => pow_pos (tanh_mem (step_pos n)).1 _⟩
    simpa [singular,K,Function.comp_def] using
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_inv_nhdsGT_zero.comp hu)
  · have hd : Tendsto (fun n => 1 - (1-tanh (step n)^2)*x) atTop (𝓝 (1-x)) := by
      simpa using (((tanh_limit.pow 2).const_sub 1).mul_const x).const_sub 1
    rw [singular, if_neg hx]
    exact ENNReal.tendsto_ofReal (hd.inv₀ (sub_ne_zero.mpr (Ne.symm hx)))

theorem Law.fatou (hl : Law m a μ) (hghs : ∀ h : ℝ, 0 < h → m (tanh h) ≤ h*X) :
    (∫⁻ x, singular x ∂μ) ≤ ENNReal.ofReal X := by
  let g (n : ℕ) (x : ℝ) := ENNReal.ofReal (K (step n) x)
  have hs : singular = fun x => liminf (fun n => g n x) atTop :=
    funext fun x => (singular_limit x).liminf_eq.symm
  rw [hs]
  refine (lintegral_liminf_le (fun n => (K_meas (step n)).ennreal_ofReal)).trans ?_
  have hu := ENNReal.tendsto_ofReal (slope_limit X)
  apply le_trans _ hu.liminf_eq.le
  refine liminf_le_liminf ?_
  refine Eventually.of_forall (fun n => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hl.integrable (step_pos n)) (hl.nonneg (step_pos n))]
  exact ENNReal.ofReal_le_ofReal (hl.normalized hghs (step_pos n))

theorem Law.susceptibility (hl : Law m a μ)
    (hghs : ∀ h : ℝ, 0 < h → m (Real.tanh h) ≤ h*X) :
    (∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) 1) ∧ Integrable (fun x : ℝ => (1-x)⁻¹) μ ∧
      (∫ x, (1-x)⁻¹ ∂μ) ≤ X := by
  have hX : 0 ≤ X := by
    have hu := hl.normalized hghs (by norm_num : (0:ℝ) < 1)
    have hn := integral_nonneg_of_ae (hl.nonneg (by norm_num : (0:ℝ) < 1))
    have ht := hn.trans hu
    rw [one_mul, le_div_iff₀ (tanh_mem (by norm_num : (0:ℝ) < 1)).1, zero_mul] at ht
    exact ht
  have hb := hl.fatou hghs
  have hfin := hb.trans_lt ENNReal.ofReal_lt_top
  have hi : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) 1 := by
    filter_upwards [hl.support, ae_lt_top singular_meas hfin.ne] with x hx hf
    exact ⟨hx.1, hx.2.lt_of_ne (by intro he; simp [he, singular] at hf)⟩
  have hn : 0 ≤ᵐ[μ] (fun x : ℝ => (1-x)⁻¹) := by
    filter_upwards [hi] with x hx using (inv_pos.mpr (sub_pos.mpr hx.2)).le
  have he : (∫⁻ x, ENNReal.ofReal ((1-x)⁻¹) ∂μ) = ∫⁻ x, singular x ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hi] with x hx using (if_neg hx.2.ne).symm
  have hm : AEStronglyMeasurable (fun x : ℝ => (1-x)⁻¹) μ :=
    (by fun_prop : Measurable (fun x : ℝ => (1-x)⁻¹)).aestronglyMeasurable
  refine ⟨hi, ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt hfin)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm, he]
  exact ENNReal.toReal_le_of_le_ofReal hX hb

end FieldInterval.LeeYang
