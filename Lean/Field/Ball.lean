import Field.GaussianVolume
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Spherical coordinates on ℝ³. We determine the area factor by evaluating
the same Gaussian in product and in radial coordinates. -/

namespace FieldInterval.Ball
noncomputable section

open Real MeasureTheory Set Metric

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem toEuclidean (k : Momentum) :
    ‖WithLp.toLp 2 k‖ = √(radiusSq k) := by
  simp [EuclideanSpace.norm_eq, radiusSq, Real.norm_eq_abs, sq_abs]

theorem spherical (f : ℝ → ℝ) :
    (∫ k : Momentum, f (√(radiusSq k))) =
    3 * volume.real (ball (0:E) 1) * (∫ r in Ioi (0:ℝ), r^2*f r) := by
  have he := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun k : E => f ‖k‖)
  simp only [toEuclidean] at he
  rw [he, integral_fun_norm_addHaar]
  simp [E, finrank_euclideanSpace, smul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem gaussian_second :
    (∫ r in Ioi (0:ℝ), r^2*exp (-(r^2))) = √π/4 := by
  have h : Real.Gamma (1/2+1) = √π/2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [Real.Gamma_eq_integral (by norm_num), ← integral_comp_rpow_Ioi_of_pos zero_lt_two] at h
  have he : (∫ r in Ioi (0:ℝ), 2*(r^2*exp (-(r^2)))) = √π/2 := by
    apply Eq.trans _ h
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [smul_eq_mul, ← Real.rpow_mul (le_of_lt hx)]
    norm_num
    ring
  rw [integral_const_mul] at he
  linarith

theorem area : 3 * volume.real (ball (0:E) 1) = 4*π := by
  have h := spherical (fun r => exp (-(r^2)))
  have he : (fun k : Momentum => exp (-(√(radiusSq k)^2))) = Walk.heat 1 := by
    ext k
    have hr : 0 ≤ radiusSq k := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp [Walk.heat, Real.sq_sqrt hr]
  rw [he, Walk.integral_heat_volume, div_one, gaussian_second] at h
  apply mul_right_cancel₀ (show √π ≠ 0 by positivity)
  have he' := congrArg (fun r : ℝ => r*√π) (Real.sq_sqrt Real.pi_pos.le)
  linarith only [h,he']

theorem shell_integral {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (f : ℝ → ℝ) :
    (∫ k : Momentum, (Ioc u v).indicator f (√(radiusSq k)) ∂Walk.normalizedVolume) =
    (∫ r in u..v, r^2*f r)/(2*π^2) := by
  unfold Walk.normalizedVolume
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, spherical, area]
  have h : (fun r : ℝ => r^2 * (Ioc u v).indicator f r) =
      (Ioc u v).indicator (fun r => r^2*f r) := by
    ext r
    by_cases hr : r ∈ Ioc u v <;> simp [hr]
  rw [h, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr
    (show Ioc u v ⊆ Ioi 0 from fun r hr => hu.trans_lt hr.1),
    intervalIntegral.integral_of_le hv]
  field_simp
  ring

def core (t x : ℝ) (k : Momentum) :=
  (Ioc 0 (cutoff t x)).indicator (fun _ => x^2) (√(radiusSq k))

def shell (t x R : ℝ) (k : Momentum) :=
  (Ioc (cutoff t x) R).indicator (fun r => (t*r^2)⁻¹ ^ 2) (√(radiusSq k))

theorem core_integral {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    (∫ k, core t x k ∂Walk.normalizedVolume) =
      (∫ r in (0:ℝ)..cutoff t x, x^2 * r^2) / (2*π^2) := by
  have hc : 0 < cutoff t x := by unfold cutoff; positivity
  unfold core
  rw [shell_integral le_rfl hc.le]
  simp_rw [mul_comm (x^2)]

theorem outer_integral {t x R : ℝ} (ht : 0 < t) (hx : 0 < x) (hR : cutoff t x ≤ R) :
    (∫ k, shell t x R k ∂Walk.normalizedVolume) =
      (∫ r in cutoff t x..R, (t^2)⁻¹ * r^(-2:ℤ))/(2*π^2) := by
  have hc : 0 < cutoff t x := by unfold cutoff; positivity
  unfold shell
  rw [shell_integral hc.le hR]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hR] at hr
  have hp := hc.trans_le hr.1
  dsimp only
  rw [show (-2:ℤ) = -↑(2:ℕ) by norm_num,zpow_neg,zpow_natCast]
  field_simp

theorem core_pos {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    0 < ∫ k, core t x k ∂Walk.normalizedVolume := by
  have hc : 0 < cutoff t x := by unfold cutoff; positivity
  rw [core_integral ht hx, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  positivity

theorem outer_pos {t x R : ℝ} (ht : 0 < t) (hx : 0 < x) (hR : cutoff t x < R) :
    0 < ∫ k, shell t x R k ∂Walk.normalizedVolume := by
  have hc : 0 < cutoff t x := by unfold cutoff; positivity
  have hn : (0:ℝ) ∉ Set.uIcc (cutoff t x) R := by
    rw [Set.uIcc_of_le hR.le]
    exact fun h => hc.not_ge h.1
  have he : (∫ r in cutoff t x..R, r^(-2:ℤ)) = (cutoff t x)⁻¹ - R⁻¹ := by
    rw [integral_zpow (Or.inr ⟨by norm_num,hn⟩)]
    norm_num
    ring
  rw [outer_integral ht hx hR.le,intervalIntegral.integral_const_mul,he]
  have hp := sub_pos.mpr (one_div_lt_one_div_of_lt hc hR)
  simp only [one_div] at hp
  positivity

theorem ball_cover {t x R : ℝ} (ht : 0 < t) (hx : 0 < x)
    (k : Momentum) (hk : ∀ i, |k i| ≤ π) (hR : 2*π ≤ R) :
    envelope t x k ≤ core t x k + shell t x R k := by
  have hr : 0 ≤ radiusSq k := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : radiusSq k ≤ 3*π^2 := by
    have hc := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show (k i)^2 ≤ π^2 by simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (k i)) (hk i) 2))
    simpa [radiusSq] using hc
  have hh : √(radiusSq k) ≤ R :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg π]⟩ :
      √(radiusSq k) ≤ 2*π).trans hR
  have hcore : 0 ≤ core t x k := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hshell : 0 ≤ shell t x R k := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hpos : 0 ≤ min x (t*radiusSq k)⁻¹ := le_min hx.le (by positivity)
  rcases hr.eq_or_lt with hz|hp
  · have hzero : envelope t x k = 0 := by
      unfold envelope
      simp [← hz, min_eq_right hx.le]
    rw [hzero]
    exact add_nonneg hcore hshell
  by_cases hu : √(radiusSq k) ≤ cutoff t x
  · apply le_trans _ (le_add_of_nonneg_right hshell)
    unfold core
    rw [Set.indicator_of_mem (show √(radiusSq k) ∈ Ioc 0 (cutoff t x) from
      ⟨Real.sqrt_pos.mpr hp,hu⟩)]
    exact pow_le_pow_left₀ hpos (min_le_left _ _) 2
  · apply le_trans _ (le_add_of_nonneg_left hcore)
    unfold shell
    rw [Set.indicator_of_mem (show √(radiusSq k) ∈ Ioc (cutoff t x) R from
      ⟨lt_of_not_ge hu,hh⟩)]
    rw [Real.sq_sqrt hr]
    exact pow_le_pow_left₀ hpos (min_le_right _ _) 2

theorem radial_comparison {μ : Measure Momentum} (hd : μ ≤ Walk.normalizedVolume)
    (hk : ∀ᵐ k ∂μ, ∀ i, |k i| ≤ π) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    Integrable (envelope t x) μ ∧ ∃ R, cutoff t x ≤ R ∧
      (∫ k, envelope t x k ∂μ) ≤ radial t x R := by
  let R := cutoff t x + 2*π
  have hc : 0 < cutoff t x := by unfold cutoff; positivity
  have hr : cutoff t x < R := by unfold R; linarith [Real.pi_pos]
  have hR : 2*π ≤ R := by unfold R; linarith
  have hi : Integrable (core t x) Walk.normalizedVolume := by
    by_contra h
    exact (core_pos ht hx).ne' (integral_undef h)
  have hj : Integrable (shell t x R) Walk.normalizedVolume := by
    by_contra h
    exact (outer_pos ht hx hr).ne' (integral_undef h)
  have hf := hi.add hj
  have hdom : ∀ᵐ k ∂μ, envelope t x k ≤ core t x k + shell t x R k := by
    filter_upwards [hk] with k h
    exact ball_cover ht hx k h hR
  have hfi : Integrable (envelope t x) μ := by
    have hmeas : Measurable (envelope t x) := by unfold envelope radiusSq; fun_prop
    apply (hf.mono_measure hd).mono' hmeas.aestronglyMeasurable
    filter_upwards [hdom] with k h
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ envelope t x k from sq_nonneg _)]
    exact h
  refine ⟨hfi,R,hr.le,?_⟩
  apply (integral_mono_ae hfi (hf.mono_measure hd) hdom).trans
  have hnn : 0 ≤ᵐ[Walk.normalizedVolume] (core t x + shell t x R) :=
    Filter.Eventually.of_forall fun k => add_nonneg
      (show 0 ≤ core t x k from Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
      (show 0 ≤ shell t x R k from Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  apply (integral_mono_measure hd hnn hf).trans
  rw [integral_add' hi hj,core_integral ht hx,outer_integral ht hx hr.le,← add_div]
  exact le_rfl

end
end FieldInterval.Ball
