import Field.Green

/-! Reduction of the walk tail to reflection symmetry and the ordinary
Gaussian integral on the enclosing space. -/

namespace FieldInterval.Walk
noncomputable section
open Real MeasureTheory

def positiveWave (k : Momentum) := max (1 - dispersion k/6) 0

def heat (u : ℝ) (k : Momentum) := exp (-u * radiusSq k)

theorem wave_bound (n : ℕ) (k : Momentum) (hk : ∀ i, |k i| ≤ π) :
    positiveWave k ^ (2*n) ≤ heat (320*n/969) k + exp (-20*n/969) := by
  have h : positiveWave k ≤ exp (-dispersion k/6) := by
    refine max_le ?_ (exp_pos _).le
    linarith only [Real.add_one_le_exp (-dispersion k/6)]
  have he := pow_le_pow_left₀ (show 0 ≤ positiveWave k from le_max_right _ _) h (2*n)
  rw [← Real.exp_nat_mul] at he
  push_cast at he
  apply he.trans
  have hd := dispersion_small_ball k hk
  unfold heat
  have hn := Nat.cast_nonneg (α := ℝ) n
  rcases le_total (radiusSq k) (1/16) with hm|hm
  · rw [min_eq_left hm] at hd
    apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd hn]
  · rw [min_eq_right hm] at hd
    apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd hn]

/-- Reflection on the cube identifies even moments with twice the positive
part. Gaussian domination is the extension of a nonnegative integrand
from the normalized cube to all of 3-space. -/
structure WalkInput (μ : Measure Momentum) : Prop where
  domain : ∀ᵐ k ∂μ, ∀ i, |k i| ≤ π
  reflected : ∀ n : ℕ, 0 < n → returnProb n = 2 * ∫ k, positiveWave k ^ (2*n) ∂μ
  heatBound : ∀ u : ℝ, 0 < u → (∫ k, heat u k ∂μ) ≤ (1/(4*π*u))^(3/2:ℝ)

theorem heat_integrable {μ : Measure Momentum} [IsProbabilityMeasure μ]
    {u : ℝ} (hu : 0 < u) : Integrable (heat u) μ := by
  have hc : Continuous (heat u) := by unfold heat radiusSq; fun_prop
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with k
  have hr : 0 ≤ radiusSq k := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold heat
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hr

theorem WalkInput.gaussian_comparison {μ : Measure Momentum} [IsProbabilityMeasure μ]
    (H : WalkInput μ) (n : ℕ) (hn : 1000 ≤ n) : returnProb n ≤ gaussian n := by
  have hp : 0 < n := by omega
  have hu : 0 < (320:ℝ)*n/969 := by positivity
  have hc : Continuous (fun k : Momentum => positiveWave k ^ (2*n)) := by
    unfold positiveWave dispersion
    fun_prop
  have h := (heat_integrable (μ := μ) hu).add (integrable_const (exp (-20*n/969)))
  have hb : ∀ᵐ k ∂μ, positiveWave k ^ (2*n) ≤ heat (320*n/969) k + exp (-20*n/969) := by
    filter_upwards [H.domain] with k hk
    exact wave_bound n k hk
  have hi := h.mono' hc.aestronglyMeasurable (by
    filter_upwards [hb] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (show 0 ≤ positiveWave k from le_max_right _ _) _)]
    exact hk)
  have he := integral_mono_ae hi h hb
  rw [integral_add' (heat_integrable hu) (integrable_const _), integral_const,
    probReal_univ, one_smul] at he
  have hu' := H.heatBound _ hu
  rw [show (1:ℝ)/(4*π*(320*n/969)) = 969/(1280*π*n) by ring] at hu'
  rw [H.reflected n hp]
  unfold gaussian
  linarith only [he,hu']

end
end FieldInterval.Walk
