import Field.Certified
import Field.WaveSeries

/-! The cubic interval under ordinary Fourier moment hypotheses. -/

namespace FieldInterval

open Polynomial MeasureTheory Set Walk

/-- No Green sum, reciprocal integrability, or evaluated Gaussian bound is
assumed. The measure must satisfy WaveInput, in particular the closed-walk
identities at each individual even order and reflection symmetry. -/
theorem cubic_wave_certificate {L : ℕ} (hL : 2 ≤ L) :
    ∃ p : ℚ[X], Trial L p ∧
    ∀ {rows : ℕ → ℚ[X]} {c : ℝ} {M χ : ℝ → ℝ} {μ : Measure Momentum}
      [IsProbabilityMeasure μ],
    PhysicalRows rows c M χ (4/11) (4/9) → 0 ≤ c → Ordered c M → PathComparison M →
    SubcriticalInput μ c χ → WaveInput μ →
    let I := rationalInterval L (rationalStatistic L p rows)
    c ∈ Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  obtain ⟨p,hp,h⟩ := cubic_certificate hL
  refine ⟨p,hp,?_⟩
  intro rows c M χ μ _ hrows hc hd hpath hf hw
  exact h hrows hc hd hpath hf hw.integrable hw.series hw.toWalkInput

end FieldInterval
