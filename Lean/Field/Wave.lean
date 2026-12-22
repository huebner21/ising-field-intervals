import Field.GaussianVolume
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Green expansion from ordinary Fourier moments and spectral reflection.
No interchange of a signed non-absolutely-convergent series is needed. -/

namespace FieldInterval.Walk
noncomputable section
open Real MeasureTheory Filter
open scoped Topology

def wave (k : Momentum) := 1 - dispersion k/6

/-- Only ordinary individual even moments are assumed here. The remaining
hypotheses describe support, reflection, and normalization of the cube. -/
structure WaveInput (μ : Measure Momentum) : Prop where
  domain : ∀ᵐ k ∂μ, ∀ i, |k i| ≤ π
  support : ∀ᵐ k ∂μ, |wave k| < 1
  dominated : μ ≤ normalizedVolume
  symmetric : ∀ f : ℝ → ℝ, Continuous f →
    (∫ k, f (wave k) ∂μ) = ∫ k, f (-wave k) ∂μ
  even : ∀ n : ℕ, (∫ k, wave k ^ (2*n) ∂μ) = returnProb n

variable {μ : Measure Momentum} [IsProbabilityMeasure μ]

theorem WaveInput.integrable_power (H : WaveInput μ) (n : ℕ) :
    Integrable (fun k => wave k ^ n) μ := by
  have hc : Continuous (fun k => wave k ^ n) := by unfold wave dispersion; fun_prop
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [H.support] with k hk
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hk.le

omit [IsProbabilityMeasure μ] in
theorem WaveInput.odd (H : WaveInput μ) (n : ℕ) :
    (∫ k, wave k ^ (2*n+1) ∂μ) = 0 := by
  have h := H.symmetric (fun t => t^(2*n+1)) (by fun_prop)
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  simp only [ho.neg_pow, integral_neg] at h
  linarith

theorem WaveInput.reflected (H : WaveInput μ) (n : ℕ) (hn : 0 < n) :
    returnProb n = 2 * ∫ k, positiveWave k ^ (2*n) ∂μ := by
  have hint : ∀ f : Momentum → ℝ, Continuous f → (∀ k, |f k| = |wave k|) →
      Integrable (fun k => (max (f k) 0)^(2*n)) μ := by
    intro f hc he
    have hc' : Continuous (fun k => (max (f k) 0)^(2*n)) := by fun_prop
    refine (integrable_const (1:ℝ)).mono' hc'.aestronglyMeasurable ?_
    filter_upwards [H.support] with k hk
    rw [Real.norm_eq_abs,abs_pow,abs_of_nonneg (le_max_right _ _)]
    exact pow_le_one₀ (le_max_right _ _) (max_le
      ((le_abs_self _).trans ((he k).trans_le hk.le)) zero_le_one)
  have h1 := hint wave (by unfold wave dispersion; fun_prop) (by intro k; rfl)
  have h2 := hint (fun k => -wave k) (by unfold wave dispersion; fun_prop) (fun k => abs_neg _)
  have hs := H.symmetric (fun t => (max t 0)^(2*n)) (by fun_prop)
  have hi : ∀ k, wave k^(2*n) =
      (max (wave k) 0)^(2*n) + (max (-wave k) 0)^(2*n) := by
    intro k
    have hne : 2*n ≠ 0 := by omega
    rcases le_total (wave k) 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_pow hne, zero_add,
        (even_two_mul n).neg_pow]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_pow hne, add_zero]
  rw [← H.even]
  simp_rw [hi]
  rw [integral_add h1 h2, ← hs, two_mul (∫ k, positiveWave k ^ (2*n) ∂μ)]
  rfl

theorem WaveInput.toWalkInput (H : WaveInput μ) : WalkInput μ :=
  of_volume H.dominated H.domain H.reflected

def summand (n : ℕ) (k : Momentum) :=
  (wave k ^ (2*n) + wave k ^ (2*n+1))/6

theorem summand_sum {k : Momentum} (hk : |wave k| < 1) :
    HasSum (fun n => summand n k) (dispersion k)⁻¹ := by
  have hh : wave k ^ 2 < 1 := by nlinarith [abs_lt.mp hk]
  have h := (hasSum_geometric_of_lt_one (sq_nonneg (wave k)) hh).mul_right ((1+wave k)/6)
  have he : (1-wave k^2)⁻¹ * ((1+wave k)/6) = (dispersion k)⁻¹ := by
    have hp : 0 < dispersion k := by
      have hh' := (abs_lt.mp hk).2
      unfold wave at hh'
      linarith
    have hn : 0 < 1-wave k^2 := sub_pos.mpr hh
    field_simp
    unfold wave
    ring
  rw [he] at h
  apply h.congr_fun
  intro n
  unfold summand
  rw [pow_succ, pow_mul]
  ring

theorem WaveInput.green_series (H : WaveInput μ)
    (hint : Integrable (fun k : Momentum => (dispersion k)⁻¹) μ) :
    HasSum (fun n => returnProb n / 6) (∫ k, (dispersion k)⁻¹ ∂μ) := by
  have hfi : ∀ i, Integrable (summand i) μ := by
    intro i
    exact ((H.integrable_power _).add (H.integrable_power _)).div_const _
  have hei : ∀ i, (∫ k, summand i k ∂μ) = returnProb i / 6 := by
    intro i
    unfold summand
    rw [integral_div, integral_add (H.integrable_power _) (H.integrable_power _),
      H.even, H.odd, add_zero]
  let F := fun (n : ℕ) (k : Momentum) => ∑ i ∈ Finset.range n, summand i k
  have hFe : ∀ n, (∫ k, F n k ∂μ) = ∑ i ∈ Finset.range n, returnProb i / 6 := by
    intro n
    unfold F
    rw [integral_finset_sum _ (fun i _ => hfi i)]
    simp_rw [hei]
  have hlim : Tendsto (fun n => ∫ k, F n k ∂μ) atTop (𝓝 (∫ k, (dispersion k)⁻¹ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun k => (dispersion k)⁻¹)
      (fun n => (integrable_finset_sum _ (fun i _ => hfi i)).aestronglyMeasurable) hint ?_ ?_
    · intro n
      filter_upwards [H.support] with k hk
      have hnon : ∀ i, 0 ≤ summand i k := by
        intro i
        have h1 : 0 ≤ 1+wave k := by linarith [(abs_lt.mp hk).1]
        have h2 := mul_nonneg (pow_nonneg (sq_nonneg (wave k)) i) h1
        unfold summand
        rw [pow_succ, pow_mul]
        linarith only [h2]
      unfold F
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => hnon i))]
      exact ((summand_sum hk).summable.sum_le_tsum _ (fun i _ => hnon i)).trans_eq (summand_sum hk).tsum_eq
    · filter_upwards [H.support] with k hk
      exact (summand_sum hk).tendsto_sum_nat
  simp_rw [hFe] at hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold returnProb; positivity) _).mpr hlim

end
end FieldInterval.Walk
