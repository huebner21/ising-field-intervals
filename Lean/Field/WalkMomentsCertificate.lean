import Field.WalkMomentsProduct
import Field.BallCertificate
namespace FieldInterval
noncomputable section
open Real MeasureTheory Walk Set Polynomial Finset

namespace Walk

theorem cube_second : Factors cubeLaw plane (coord 2) := by
  intro a b
  let f : ℕ → Momentum → ℝ := fun i k =>
    coord 0 k ^ i * coord 1 k ^ (a-i) * (a.choose i : ℝ)
  have hi : ∀ i j : ℕ, Integrable (fun k => coord 0 k ^ i * coord 1 k ^ j) cubeLaw := by
    intro i j
    have hc : Continuous (fun k => coord 0 k ^ i * coord 1 k ^ j) :=
      ((coord_continuous _).pow _).mul ((coord_continuous _).pow _)
    apply (integrable_const ((2:ℝ)^i*2^j)).mono' hc.aestronglyMeasurable
    filter_upwards with k
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (coord_bound 0 k) i)
      (pow_le_pow_left₀ (abs_nonneg _) (coord_bound 1 k) j) (by positivity) (by positivity)
  have hf : ∀ i, Integrable (f i) cubeLaw := fun i => (hi i (a-i)).mul_const _
  have hg : ∀ i, Integrable (fun k => f i k * coord 2 k ^ b) cubeLaw := by
    intro i
    apply (hf i).mul_bdd (c := (2:ℝ)^b) ((coord_continuous 2).pow b).aestronglyMeasurable
    filter_upwards with k
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (coord_bound 2 k) b
  have hp : ∀ k, plane k ^ a = ∑ i ∈ range (a+1), f i k := fun k => add_pow _ _ _
  simp_rw [hp,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => hg i), integral_finset_sum _ (fun i _=>hf i), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h0 := cube_mixed i (a-i) 0
  have hz : axis 0 = 1 := by simpa using axis_even 0
  simp only [pow_zero,mul_one,hz] at h0
  dsimp only [f]
  simp_rw [mul_right_comm _ (a.choose i:ℝ) (coord 2 _ ^ b),integral_mul_const]
  rw [cube_mixed,h0]
  ring

theorem cube_even (n : ℕ) : (∫ k, wave k ^ (2*n) ∂cubeLaw) = returnProb n := by
  have hz : axis 0 = 1 := by simpa using axis_even 0
  have h0 : ∀ i : ℕ, (∫ k, coord 0 k ^ i ∂cubeLaw) = axis i := by
    intro i
    simpa [hz] using cube_mixed i 0 0
  apply cube_moment h0 _ cube_second n
  intro i j
  rw [h0]
  simpa [hz] using cube_mixed i j 0

end Walk

/-- No Fourier moment assumptions. The measure on the Brillouin cube
is uniquely determined by the volume bound and total mass. -/
theorem cubic_box_certificate {L : ℕ} (hL : 2 ≤ L) :
    ∃ p : ℚ[X], Trial L p ∧
    ∀ {rows : ℕ → ℚ[X]} {c : ℝ} {M χ : ℝ → ℝ} {μ : Measure Momentum}
      [IsProbabilityMeasure μ],
    PhysicalRows rows c M χ (4/11) (4/9) → 0 ≤ c → Ordered c M → PathComparison M →
    SpectrumInput μ c χ → μ ≤ normalizedVolume → (∀ᵐ k ∂μ, ∀ i, |k i| ≤ π) →
    (∀ᵐ k ∂μ, |wave k| < 1) →
    (∀ f : ℝ → ℝ, Continuous f → (∫ k, f (wave k) ∂μ) = ∫ k, f (-wave k) ∂μ) →
    let I := rationalInterval L (rationalStatistic L p rows)
    c ∈ Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  obtain ⟨p,hp,h⟩ := cubic_spectrum_certificate hL
  refine ⟨p,hp,?_⟩
  intro rows c M χ μ _ hrows hc hd hpath hf hv hk hs hr
  apply h hrows hc hd hpath hf
  refine ⟨hk,hs,hv,hr,?_⟩
  rw [cube_unique hv hk]
  exact cube_even

end
end FieldInterval
