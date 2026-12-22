import Field.Wave

/-! Absolute summability from the Gaussian tail. In particular reciprocal
integrability follows here, without a separate assumption at the origin. -/

namespace FieldInterval.Walk
noncomputable section
open Real MeasureTheory

variable {μ : Measure Momentum} [IsProbabilityMeasure μ]

theorem WaveInput.prob_summable (H : WaveInput μ) :
    Summable (fun n => returnProb n / 6) := by
  let c := (∑ i ∈ Finset.range 1001, returnProb i / 6) + 0.238/(3*√1000)
  apply summable_of_sum_range_le (c := c) (fun n => by unfold returnProb; positivity)
  intro n
  apply le_trans _ (show (∑ i ∈ Finset.range (1001+n), returnProb i / 6) ≤ c from
    (le_add_of_nonneg_right (by positivity)).trans (finite_tail H.toWalkInput.gaussian_comparison n))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun i _ _ => by unfold returnProb; positivity)

theorem WaveInput.series (H : WaveInput μ) :
    HasSum (fun n => returnProb n / 6) (∫ k, (dispersion k)⁻¹ ∂μ) := by
  have hfi : ∀ i, Integrable (summand i) μ := by
    intro i
    exact ((H.integrable_power _).add (H.integrable_power _)).div_const _
  have hei : ∀ i, (∫ k, summand i k ∂μ) = returnProb i / 6 := by
    intro i
    unfold summand
    rw [integral_div, integral_add (H.integrable_power _) (H.integrable_power _),
      H.even, H.odd, add_zero]
  have hsum : Summable (fun i => ∫ k, ‖summand i k‖ ∂μ) := by
    apply H.prob_summable.congr
    intro i
    rw [← hei]
    apply integral_congr_ae
    filter_upwards [H.support] with k hk
    have hnon : 0 ≤ summand i k := by
      have h1 : 0 ≤ 1+wave k := by linarith [(abs_lt.mp hk).1]
      have h2 := mul_nonneg (pow_nonneg (sq_nonneg (wave k)) i) h1
      unfold summand
      rw [pow_succ, pow_mul]
      linarith only [h2]
    exact (Real.norm_of_nonneg hnon).symm
  have he : (∫ k, (∑' i, summand i k) ∂μ) = ∫ k, (dispersion k)⁻¹ ∂μ := by
    apply integral_congr_ae
    filter_upwards [H.support] with k hk
    exact (summand_sum hk).tsum_eq
  have hs := hasSum_integral_of_summable_integral_norm hfi hsum
  rw [he] at hs
  exact hs.congr_fun (fun i => (hei i).symm)

theorem WaveInput.integrable (H : WaveInput μ) :
    Integrable (fun k : Momentum => (dispersion k)⁻¹) μ := by
  by_contra h
  have hu := H.series
  rw [integral_undef h] at hu
  have hlo := (hu.summable.sum_le_tsum ({0} : Finset ℕ)
    (fun i _ => by unfold returnProb; positivity)).trans_eq hu.tsum_eq
  norm_num [returnProb,row] at hlo

end
end FieldInterval.Walk
