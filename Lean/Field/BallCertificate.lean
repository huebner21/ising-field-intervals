import Field.Ball
import Field.WaveCertificate

/-! Cubic certificate using pointwise Fourier inputs. Gaussian comparison,
spherical domination and integration of the susceptibility inequality are
derived, not assumed. -/

namespace FieldInterval
noncomputable section

open MeasureTheory Walk Polynomial Set Real

theorem positive_radius {k : Momentum} (h : |wave k| < 1) : 0 < radiusSq k := by
  by_contra! hzero
  have he : ∀ i, k i = 0 := by
    intro i
    have hu : (k i)^2 ≤ radiusSq k :=
      Finset.single_le_sum (f := fun j => (k j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  simp [wave,dispersion,he] at h

/-- Parseval is incorporated in the AF inequality through the Fourier square integral. -/
structure SpectrumInput (μ : Measure Momentum) (c : ℝ) (X : ℝ → ℝ) : Prop where
  positive : ∀ t, 1/5 ≤ t → t < c → 0 < X t
  estimates : ∀ t, 1/5 ≤ t → t < c → ∃ (v : ℝ) (F : Momentum → ℝ),
    HasDerivAt X v t ∧
    (∀ᵐ k ∂μ, 0 ≤ F k ∧ F k ≤ X t ∧ F k ≤ (t*dispersion k)⁻¹) ∧
    (∫ k, F k ∂μ) = 1 ∧
    6 * X t ^ 2 ≤ (1 + 12*t*(∫ k, F k ^ 2 ∂μ))*v

theorem SpectrumInput.reduce {μ : Measure Momentum} [IsProbabilityMeasure μ]
    {c : ℝ} {X : ℝ → ℝ} (H : SpectrumInput μ c X) (W : WaveInput μ) :
    SubcriticalInput μ c X := by
  refine ⟨H.positive, ?_⟩
  intro t ht hc
  obtain ⟨v,F,hv,hbound,hnorm,haf⟩ := H.estimates t ht hc
  have hint : Integrable F μ := by
    by_contra h
    rw [integral_undef h] at hnorm
    exact zero_ne_one hnorm
  have hsq : Integrable (fun k => F k ^ 2) μ := by
    apply (integrable_const (X t ^ 2)).mono' (hint.aemeasurable.pow_const 2).aestronglyMeasurable
    filter_upwards [hbound] with k hk
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hk.1 hk.2.1 2
  obtain ⟨he,hg⟩ := Ball.radial_comparison W.dominated W.domain
    (show 0 < t by linarith) (H.positive t ht hc)
  refine ⟨_,v,F,hv,haf, ?_,hbound,hint,hsq,he,hnorm,rfl,hg⟩
  filter_upwards [W.domain,W.support] with k hk hs
  exact ⟨hk,positive_radius hs⟩

/-- A rational enclosure with the full spherical and Gaussian computations.
The remaining assumptions concern the model and individual Fourier moments. -/
theorem cubic_spectrum_certificate {L : ℕ} (hL : 2 ≤ L) :
    ∃ p : ℚ[X], Trial L p ∧
    ∀ {rows : ℕ → ℚ[X]} {c : ℝ} {M χ : ℝ → ℝ} {μ : Measure Momentum}
      [IsProbabilityMeasure μ],
    PhysicalRows rows c M χ (4/11) (4/9) → 0 ≤ c → Ordered c M → PathComparison M →
    SpectrumInput μ c χ → WaveInput μ →
    let I := rationalInterval L (rationalStatistic L p rows)
    c ∈ Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  obtain ⟨p,hp,h⟩ := cubic_wave_certificate hL
  refine ⟨p,hp,?_⟩
  intro rows c M χ μ _ hrows hc hd hpath hf hw
  exact h hrows hc hd hpath (hf.reduce hw) hw

end
end FieldInterval
