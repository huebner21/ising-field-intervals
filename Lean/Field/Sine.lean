import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Elementary sine inequalities with rational constants. -/
namespace FieldInterval
noncomputable section

open Real

private theorem from_derivative {f : ℝ → ℝ} (hz : 0 ≤ f 0)
    (hd : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have H : ∀ t ∈ Set.Ici (0:ℝ), DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    intro t ht
    obtain ⟨d,h,h'⟩ := hd t ht
    exact ⟨h.differentiableAt, h'.trans_eq h.deriv.symm⟩
  have mono : MonotoneOn f (Set.Ici (0:ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (H t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (H t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (H t (interior_subset ht)).2)
  exact fun x hx => hz.trans (mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

theorem sin_seventh {x : ℝ} (hx : 0 ≤ x) :
    x - x^3/6 + x^5/120 - x^7/5040 ≤ sin x := by
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - 1 + t^2/2 := by
    apply from_derivative (f := fun t => cos t - 1 + t^2/2) (by simp)
    intro t ht
    refine ⟨_, ((hasDerivAt_cos t).sub_const 1).add (((hasDerivAt_id' t).pow 2).div_const 2), ?_⟩
    norm_num
    linarith [Real.sin_le ht]
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - t + t^3/6 := by
    apply from_derivative (f := fun t => sin t - t + t^3/6) (by simp)
    intro t ht
    refine ⟨_, ((hasDerivAt_sin t).sub (hasDerivAt_id' t)).add
      (((hasDerivAt_id' t).pow 3).div_const 6), ?_⟩
    norm_num
    linarith [h2 t ht]
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - cos t - t^2/2 + t^4/24 := by
    apply from_derivative (f := fun t => 1 - cos t - t^2/2 + t^4/24) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, (((hasDerivAt_cos t).const_sub 1).sub ((d.pow 2).div_const 2)).add
      ((d.pow 4).div_const 24), ?_⟩
    norm_num
    linarith [h3 t ht]
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - sin t - t^3/6 + t^5/120 := by
    apply from_derivative (f := fun t => t - sin t - t^3/6 + t^5/120) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, ((d.sub (hasDerivAt_sin t)).sub ((d.pow 3).div_const 6)).add
      ((d.pow 5).div_const 120), ?_⟩
    norm_num
    linarith [h4 t ht]
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ cos t - 1 + t^2/2 - t^4/24 + t^6/720 := by
    apply from_derivative (f := fun t => cos t - 1 + t^2/2 - t^4/24 + t^6/720) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, ((((hasDerivAt_cos t).sub_const 1).add ((d.pow 2).div_const 2)).sub
      ((d.pow 4).div_const 24)).add ((d.pow 6).div_const 720), ?_⟩
    norm_num
    linarith [h5 t ht]
  have h7 : ∀ t : ℝ, 0 ≤ t → 0 ≤ sin t - t + t^3/6 - t^5/120 + t^7/5040 := by
    apply from_derivative (f := fun t => sin t - t + t^3/6 - t^5/120 + t^7/5040) (by simp)
    intro t ht
    have d := hasDerivAt_id' t
    refine ⟨_, ((((hasDerivAt_sin t).sub d).add ((d.pow 3).div_const 6)).sub
      ((d.pow 5).div_const 120)).add ((d.pow 7).div_const 5040), ?_⟩
    norm_num
    linarith [h6 t ht]
  linarith only [h7 x hx]

theorem sin_minorant {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    t*(1-t^2/6+(t^2)^2/128) ≤ sin t := by
  have h : t^2 ≤ 2.47 := by nlinarith [Real.pi_lt_d4]
  have h1 := mul_le_mul_of_nonneg_right h (pow_nonneg ht 5)
  linarith only [h1, sin_seventh ht, pow_nonneg ht 5]

/-- The selected rational parameter is strictly in the first branch. -/
theorem angle_bounds {L : ℝ} (hL : 2 ≤ L) :
    7/6 ≤ L * arcsin (7/(6*L)) ∧ L * arcsin (7/(6*L)) < π/2 := by
  have hp : 0 < L := by linarith
  have hw : 7/(6*L) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hw' : 0 ≤ 7/(6*L) := by positivity
  have ha := Real.arcsin_nonneg.mpr hw'
  have hs := Real.sin_le ha
  rw [Real.sin_arcsin (by linarith) hw] at hs
  have t0 : 0 ≤ 1.5 / L := by positivity
  have t1 : 1.5 / L ≤ 0.75 := (div_le_iff₀ hp).mpr (by linarith)
  have t2 : 1.5 / L ≤ π/2 := by linarith [Real.pi_gt_d2]
  have hlow : 7/(6*L) ≤ sin (1.5/L) := by
    refine le_trans ?_ (sin_minorant t0 t2)
    have h3 : 7/(6*L) = 1.5/L*(7/9) := by field_simp; ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ t0
    nlinarith [sq_nonneg ((1.5/L)^2)]
  have hau := Real.arcsin_le_arcsin hlow
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) t2] at hau
  constructor
  · have hm := mul_le_mul_of_nonneg_left hs hp.le
    rw [show L*(7/(6*L)) = 7/6 by field_simp] at hm
    exact hm
  · have hm := mul_le_mul_of_nonneg_left hau hp.le
    rw [show L*(1.5/L) = 1.5 by field_simp] at hm
    linarith [Real.pi_gt_d2]

/-- Comparison constant of the polynomial at w=7/(6L). -/
theorem sine_cost {L : ℝ} (hL : 2 ≤ L) :
    (7/(6*L)) / sin (min (L * arcsin (7/(6*L))) (π/2))^2 < 1.3801/L := by
  obtain ⟨hl,hu⟩ := angle_bounds hL
  rw [min_eq_left hu.le]
  have hp : 0 < L := by linarith
  have hs := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], hl.trans hu.le⟩ ⟨by linarith [Real.pi_pos], hu.le⟩ hl
  have ht := (sin_seventh (x := 7/6) (by norm_num)).trans hs
  have ht' : 0 < sin (L * arcsin (7/(6*L))) := by linarith
  have hq := pow_le_pow_left₀ (by norm_num) ht 2
  field_simp
  linarith only [hq]

end
end FieldInterval
