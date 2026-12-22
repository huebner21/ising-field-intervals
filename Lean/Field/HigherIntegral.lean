import Field.HigherPhysical
import Field.Dispersion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integral of the higher-dimensional infrared envelope against the
normalized cube's radial distribution. The zero mode is filled in by
continuity. -/

namespace FieldInterval.Higher
noncomputable section

open Real MeasureTheory Set

/-- Continuous version of the squared minimum, including the zero mode. -/
def envelope (x t : ℝ) : ℝ := ((max x⁻¹ (t^2))⁻¹)^2

theorem envelope_eq {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    envelope x t = min x (t^2)⁻¹ ^ 2 := by
  unfold envelope
  rcases le_total (t^2) x⁻¹ with h | h
  · rw [max_eq_left h, inv_inv, min_eq_left ((le_inv_comm₀ hx (by positivity)).mpr h)]
  · have hm := inv_anti₀ (inv_pos.mpr hx) h
    rw [inv_inv] at hm
    rw [max_eq_right h, min_eq_right hm]

theorem envelope_continuous {x : ℝ} (hx : 0 < x) : Continuous (envelope x) := by
  have hn : ∀ t : ℝ, max x⁻¹ (t^2) ≠ 0 :=
    fun t => ne_of_gt ((inv_pos.mpr hx).trans_le (le_max_left _ _))
  exact ((continuous_const.max (continuous_id'.pow 2)).inv₀ hn).pow 2

def density (d : ℕ) (x t : ℝ) := (d:ℝ) * t^(d-1) * envelope x t

def radialIntegral (d : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..1, density d x t

theorem density_continuous (d : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (density d x) :=
  (continuous_const.mul (continuous_id'.pow _)).mul (envelope_continuous hx)

theorem radialIntegral_eq (d : ℕ) {x : ℝ} (hx : 0 < x) :
    radialIntegral d x = ∫ t in (0:ℝ)..1, (d:ℝ) * t^(d-1) * min x (t^2)⁻¹ ^ 2 := by
  unfold radialIntegral
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [density, envelope_eq hx ht.1]

/-- At the marginal dimension the two branches meet at x^(-1/2). -/
theorem radial_four {x : ℝ} (hx : 1 ≤ x) : radialIntegral 4 x = 1 + 2 * log x := by
  have hp := zero_lt_one.trans_le hx
  let z := (√x)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 := by
    unfold z
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hx)
  have he : z^2 = x⁻¹ := by unfold z; rw [inv_pow, Real.sq_sqrt hp.le]
  have hL : EqOn (density 4 x) (fun t => 4*x^2*t^3) (uIcc 0 z) := by
    rw [uIcc_of_le hz.le]
    intro t ht
    have h := (pow_le_pow_left₀ ht.1 ht.2 2).trans_eq he
    norm_num [density, envelope, max_eq_left h]
    ring
  have hR : EqOn (density 4 x) (fun t => 4*t⁻¹) (uIcc z 1) := by
    rw [uIcc_of_le hz']
    intro t ht
    have ht' := hz.trans_le ht.1
    have h := he.symm.trans_le (pow_le_pow_left₀ hz.le ht.1 2)
    norm_num [density, envelope, max_eq_right h]
    field_simp
  have hc := density_continuous 4 hp
  unfold radialIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 z) (hc.intervalIntegrable z 1),
      intervalIntegral.integral_congr hL, intervalIntegral.integral_congr hR,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_inv_of_pos hz zero_lt_one]
  have hz4 : z^4 = (x⁻¹)^2 := by rw [← he]; ring
  have hl : log (1/z) = log x / 2 := by
    unfold z
    rw [one_div, inv_inv, Real.log_sqrt hp.le]
  rw [hl]
  norm_num [hz4]
  field_simp
  ring

/-- Above four dimensions the unscreened inverse fourth power is integrable. -/
theorem radial_above_four {d : ℕ} (hd : 4 < d) {x : ℝ} (hx : 0 < x) :
    radialIntegral d x ≤ (d:ℝ)/(d-4) := by
  have hc : Continuous (fun t : ℝ => (d:ℝ) * t^(d-5)) :=
    continuous_const.mul (continuous_id'.pow _)
  have hm : radialIntegral d x ≤ ∫ t in (0:ℝ)..1, (d:ℝ) * t^(d-5) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      ((density_continuous d hx).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro t ht
    have hp := ht.1
    rw [density, envelope_eq hx hp]
    have hn : 0 ≤ min x (t^2)⁻¹ := le_min hx.le (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (min_le_right _ _) 2)
      (show 0 ≤ (d:ℝ) * t^(d-1) by positivity))
    rw [show d-1 = d-5+4 by omega, pow_add]
    field_simp
    exact le_rfl
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega),
    sub_zero, mul_one_div] at hm
  have he : ((d-5:ℕ):ℝ)+1 = (d:ℝ)-4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rwa [he] at hm

theorem radial_bound {d : ℕ} (hd : 4 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    (A d)^2 * radialIntegral d x ≤ bubble d x := by
  unfold bubble
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split
  · subst d
    exact (radial_four hx).le
  · exact radial_above_four (by omega) (zero_lt_one.trans_le hx)

/-- The path threshold is at least the first term of its atanh series. -/
theorem K_lower {d : ℕ} (hd : 4 ≤ d) : (2*(d:ℝ)-1)⁻¹ ≤ K (y₀ d) := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have h1 : 0 < (d:ℝ)-1 := by linarith
  have hp : 0 < 2*(d:ℝ)-1 := by linarith
  have hu : (2*(d:ℝ)-1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have he : (1+(2*(d:ℝ)-1)⁻¹)/(1-(2*(d:ℝ)-1)⁻¹) = (((d:ℝ)-1)/d)⁻¹ := by
    have h : 0 < 1-(2*(d:ℝ)-1)⁻¹ := by linarith
    rw [div_eq_iff h.ne', inv_div]
    field_simp
    ring
  have h := Real.sum_range_le_log_div (inv_pos.mpr hp).le hu 1
  rw [he, Real.log_inv] at h
  simp at h
  unfold K y₀
  push_cast
  rw [Real.log_pow]
  push_cast
  linarith only [h]

theorem K_upper : K (1/3) ≤ 1/2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  unfold K
  push_cast
  rw [one_div, Real.log_inv]
  linarith

/-- Normalized maximum coordinate, in [0,1] on the momentum cube. -/
def cubeRadius {d : ℕ} (k : Fin d → ℝ) : ℝ := ‖k‖ / π

theorem cube_dispersion {d : ℕ} (hd : 4 ≤ d) (k : Fin d → ℝ)
    (hk : ∀ i, |k i| ≤ π) : 4 * cubeRadius k ^ 2 ≤ dispersion k := by
  have hne : Finset.univ.Nonempty (α := Fin d) :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |k j|) hne
  have hn : ‖k‖ ≤ |k i| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact hi j (Finset.mem_univ _)
  have hu : cubeRadius k ≤ sin (|k i| / 2) := by
    refine le_trans ?_ (Real.mul_le_sin (by positivity) (by linarith [hk i]))
    unfold cubeRadius
    apply (div_le_div_of_nonneg_right hn Real.pi_pos.le).trans_eq
    ring
  have hf : 0 ≤ cubeRadius k := by unfold cubeRadius; positivity
  have hb := pow_le_pow_left₀ hf hu 2
  rw [Real.sin_sq_eq_half_sub, show 2 * (|k i| / 2) = |k i| by ring,
    Real.cos_abs] at hb
  have hs : 2 * (1 - cos (k i)) ≤ dispersion k :=
    Finset.single_le_sum (f := fun j => 2 * (1 - cos (k j)))
      (fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
      (Finset.mem_univ i)
  linarith only [hb,hs]

theorem cube_pointwise {d : ℕ} (hd : 4 ≤ d) (k : Fin d → ℝ)
    (hk : ∀ i, |k i| ≤ π) (hr : 0 < cubeRadius k)
    {t x F : ℝ} (ht : K (y₀ d) ≤ t) (hx : 1 ≤ x)
    (hf : 0 ≤ F) (hF : F ≤ x) (hi : F ≤ (t*dispersion k)⁻¹) :
    F^2 ≤ (A d)^2 * envelope x (cubeRadius k) := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < 2*(d:ℝ)-1 := by linarith
  have ha : 1 ≤ A d := by unfold A; linarith
  have h := (K_lower hd).trans ht
  have hdisp := cube_dispersion hd k hk
  have hsmall : F ≤ A d * (cubeRadius k ^ 2)⁻¹ := by
    apply hi.trans
    have hm := mul_le_mul h hdisp (by positivity) ((inv_pos.mpr hp).le.trans h)
    apply (inv_anti₀ (by positivity) hm).trans_eq
    unfold A
    field_simp
  have hlarge : F ≤ A d * x := hF.trans (le_mul_of_one_le_left (by linarith) ha)
  rw [envelope_eq (zero_lt_one.trans_le hx) hr, ← mul_pow]
  apply pow_le_pow_left₀ hf _ 2
  rcases le_total x (cubeRadius k ^ 2)⁻¹ with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- The only geometric inputs are the cube with its zero mode discarded
almost everywhere and the law of the normalized maximum coordinate, in
continuous test-function form. -/
structure CubeInput {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop where
  domain : ∀ᵐ k ∂μ, (∀ i, |k i| ≤ π) ∧ 0 < cubeRadius k
  distribution : ∀ g : ℝ → ℝ, Continuous g →
    Integrable (fun k => g (cubeRadius k)) μ ∧
    (∫ k, g (cubeRadius k) ∂μ) = ∫ t in (0:ℝ)..1, (d:ℝ) * t^(d-1) * g t

/-- Subcritical Fourier positivity, infrared bound, normalization and Parseval. -/
structure FourierInput {d : ℕ} (μ : Measure (Fin d → ℝ)) (t x B : ℝ)
    (F : (Fin d → ℝ) → ℝ) : Prop where
  infrared : ∀ᵐ k ∂μ, 0 ≤ F k ∧ F k ≤ x ∧ F k ≤ (t*dispersion k)⁻¹
  intF : Integrable F μ
  intSq : Integrable (fun k => F k ^ 2) μ
  normalized : ∫ k, F k ∂μ = 1
  parseval : B = ∫ k, F k ^ 2 ∂μ

theorem FourierInput.one_le {d : ℕ} (hd : 4 ≤ d) {μ : Measure (Fin d → ℝ)}
    {t x B : ℝ} {F : (Fin d → ℝ) → ℝ} (H : FourierInput μ t x B F)
    (C : CubeInput μ) : 1 ≤ x := by
  obtain ⟨hint,he⟩ := C.distribution (fun _ => x) continuous_const
  have hm := integral_mono_ae H.intF hint (H.infrared.mono (fun _ hk => hk.2.1))
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he' : ((d-1:ℕ):ℝ)+1 = (d:ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [H.normalized, he, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega),
    sub_zero, he', mul_one_div_cancel hd0.ne', one_mul] at hm
  exact hm

theorem FourierInput.estimate {d : ℕ} (hd : 4 ≤ d) {μ : Measure (Fin d → ℝ)}
    {t x B : ℝ} {F : (Fin d → ℝ) → ℝ} (H : FourierInput μ t x B F)
    (C : CubeInput μ) (ht : K (y₀ d) ≤ t) : B ≤ bubble d x := by
  have hx := H.one_le hd C
  obtain ⟨hint,he⟩ := C.distribution (envelope x) (envelope_continuous (zero_lt_one.trans_le hx))
  have hpoint : ∀ᵐ k ∂μ, F k ^ 2 ≤ (A d)^2 * envelope x (cubeRadius k) := by
    filter_upwards [C.domain,H.infrared] with k hk hf
    exact cube_pointwise hd k hk.1 hk.2 ht hx hf.1 hf.2.1 hf.2.2
  have hm := integral_mono_ae H.intSq (hint.const_mul ((A d)^2)) hpoint
  rw [← H.parseval, integral_const_mul, he] at hm
  exact hm.trans (radial_bound hd hx)

/-- The subcritical data use the AF differential inequality before
inserting the dimension-dependent bubble estimate. -/
structure SubcriticalInput {d : ℕ} (μ : Measure (Fin d → ℝ)) (c : ℝ)
    (X : ℝ → ℝ) : Prop where
  estimates : ∀ t, K (y₀ d) ≤ t → t < c →
    ∃ B v F, HasDerivAt X v t ∧ 2*d*X t ^ 2 ≤ (1+4*d*t*B)*v ∧
      FourierInput μ t (X t) B F

theorem SubcriticalInput.reduce {d : ℕ} (hd : 4 ≤ d) {μ : Measure (Fin d → ℝ)}
    {c : ℝ} {X : ℝ → ℝ} (H : SubcriticalInput μ c X)
    (C : CubeInput μ) (hc : c ≤ K (1/3)) : Estimates d c X := by
  refine ⟨hc.trans K_upper, ?_, ?_⟩
  · intro t ht ht'
    obtain ⟨_,_,_,_,_,hF⟩ := H.estimates t ht ht'
    exact hF.one_le hd C
  · intro t ht ht'
    obtain ⟨B,v,F,hv,haf,hF⟩ := H.estimates t ht ht'
    have hb : 0 ≤ B := by rw [hF.parseval]; exact integral_nonneg (fun _ => sq_nonneg _)
    exact ⟨B,v,hb,hv,haf,hF.estimate hd C ht⟩

/-- The full higher-dimensional interval follows directly from cube and
Fourier inputs, the starting bracket, and the two side comparisons. -/
theorem higher_from_fourier {d L : ℕ} (hd : 4 ≤ d) (hL : 0 < L)
    {μ : Measure (Fin d → ℝ)} {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (hstart : c ∈ Icc (K (y₀ d)) (K (1/3)))
    (hordered : ∀ y ∈ Icc (1/3) (y₀ d), c < K y →
      0 ≤ M (K y) ∧ 1 - (c/K y)^2 ≤ M (K y)^2 ∧ M (K y) ≤ (U y : ℝ))
    (hCube : CubeInput μ) (hFourier : SubcriticalInput μ c X)
    (hsub : ∀ y ∈ Icc (1/3) (y₀ d), K y < c →
      (U y : ℝ) ≤ (1.3801/L)*X (K y)) :
    let I := interval d L (constant d) U
    c ∈ Icc I.1 I.2 ∧
      I.2 - I.1 ≤ (4+6*constant d)*(weight d L / L) ^ (2/3:ℝ) :=
  higher_from_estimates hd hL hstart hordered (hFourier.reduce hd hCube hstart.2) hsub

end
end FieldInterval.Higher
