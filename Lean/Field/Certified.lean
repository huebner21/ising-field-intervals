import Field.Data
import Field.RationalInterval
import Field.WalkGeometry
import Field.HigherPhysical

/-! # The finite-row enclosure in every dimension
The polynomial is universal for a given input length. The two
applications below list the physical inequalities and geometric inputs.
-/
noncomputable section
namespace FieldInterval
open Polynomial Real MeasureTheory Set

def Ordered (c : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ t, c < t → 0 ≤ M t ∧ 1 - (c/t)^2 ≤ M t ^ 2

def PathComparison (M : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → 5*tanh t < 1 →
    ∀ h : ℝ, 0 < h → M t ≤ h * (1 + 6*tanh t / (1-5*tanh t))

open Walk in
theorem cubic_certificate {L : ℕ} (hL : 2 ≤ L) :
    ∃ p : ℚ[X], Trial L p ∧
    ∀ {rows : ℕ → ℚ[X]} {c : ℝ} {M χ : ℝ → ℝ} {μ : Measure Momentum}
      [IsProbabilityMeasure μ],
    PhysicalRows rows c M χ (4/11) (4/9) → 0 ≤ c → Ordered c M → PathComparison M →
    SubcriticalInput μ c χ → Integrable (fun k : Momentum => (dispersion k)⁻¹) μ →
    HasSum (fun n => returnProb n / 6) (∫ k, (dispersion k)⁻¹ ∂μ) → WalkInput μ →
    let I := rationalInterval L (rationalStatistic L p rows)
    c ∈ Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  obtain ⟨p,hp⟩ := trial_exists hL
  refine ⟨p,hp,?_⟩
  intro rows c M χ μ _ hrows hc hd hpath hf hint hwalk hg
  have hs := starting_interval hc hpath hd hf hint hwalk hg.gaussian_comparison
  exact rational_from_fourier hL hs (fun t _ => hd t) (hp.ordered hL hrows) hf
    (fun y hy h => (hp.subcritical hL hrows y hy h).1)

open Higher in
theorem higher_certificate {L : ℕ} (hL : 2 ≤ L) :
    ∃ p : ℚ[X], Trial L p ∧
    ∀ {d : ℕ} {rows : ℕ → ℚ[X]} {c : ℝ} {M χ : ℝ → ℝ},
    4 ≤ d → PhysicalRows rows c M χ (1/3) (y₀ d) → c ∈ Icc (K (y₀ d)) (K (1/3)) →
    Ordered c M → Estimates d c χ →
    let I := Higher.interval d L (Higher.constant d) (rationalStatistic L p rows)
    c ∈ Icc I.1 I.2 ∧ I.2 - I.1 ≤ (4+6*Higher.constant d)*(weight d L / L) ^ (2/3:ℝ) := by
  obtain ⟨p,hp⟩ := trial_exists hL
  refine ⟨p,hp,?_⟩
  intro d rows c M χ hd hrows hs horder haf
  refine higher_from_estimates (M := M) hd (by omega) hs ?_ haf ?_
  · intro y hy hc
    exact ⟨(horder _ hc).1,(horder _ hc).2,hp.ordered hL hrows y hy hc⟩
  · intro y hy hc
    obtain ⟨hb,hpos⟩ := hp.subcritical hL hrows y hy hc
    exact hb.trans (mul_le_mul_of_nonneg_right
      (sine_cost (show (2:ℝ) ≤ L by exact_mod_cast hL)).le hpos)

end FieldInterval
