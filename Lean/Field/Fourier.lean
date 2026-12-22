import Field.Radial
import Field.Grid

/-! Explicit interface to the cubic Ising model. The geometric comparison
with the radial integral, Fourier normalization, and Ising inequalities
are hypotheses. The analytic and arithmetic reductions follow in Lean. -/

namespace FieldInterval
noncomputable section

open MeasureTheory Real

abbrev Momentum := Fin 3 → ℝ

def envelope (t x : ℝ) (k : Momentum) := min x (t*radiusSq k)⁻¹ ^ 2

/-- The measure is intended as normalized volume on [-π,π]³. The geometric
hypothesis compares a nonnegative radial integrand with its integral on a ball. -/
structure FourierInput (μ : Measure Momentum) (t x B : ℝ) (F : Momentum → ℝ) : Prop where
  domain : ∀ᵐ k ∂μ, (∀ i, |k i| ≤ π) ∧ 0 < radiusSq k
  infrared : ∀ᵐ k ∂μ, 0 ≤ F k ∧ F k ≤ x ∧ F k ≤ (t*dispersion k)⁻¹
  intF : Integrable F μ
  intSq : Integrable (fun k => F k ^ 2) μ
  intEnv : Integrable (envelope t x) μ
  normalized : ∫ k, F k ∂μ = 1
  parseval : B = ∫ k, F k ^ 2 ∂μ
  radialComparison : ∃ R, cutoff t x ≤ R ∧ (∫ k, envelope t x k ∂μ) ≤ radial t x R

theorem FourierInput.estimate {μ : Measure Momentum} {t x B : ℝ} {F : Momentum → ℝ}
    (H : FourierInput μ t x B F) (ht : 0 < t) (hx : 0 < x) :
    B ≤ 2*√x/(3*π^2*t*√t) + 3/(10*t) := by
  obtain ⟨R,hR,henv⟩ := H.radialComparison
  have hpoint : ∀ᵐ k ∂μ, F k ^ 2 ≤ envelope t x k + 3/(10*t)*F k := by
    filter_upwards [H.domain, H.infrared] with k hd hf
    exact bubble_pointwise k hd.1 hd.2 ht hf.1 hf.2.1 hf.2.2
  have hb := integral_mono_ae H.intSq
    (H.intEnv.add (H.intF.const_mul (3/(10*t)))) hpoint
  rw [← H.parseval, integral_add' H.intEnv (H.intF.const_mul _),
    integral_const_mul, H.normalized, mul_one] at hb
  exact hb.trans (add_le_add_left (henv.trans (radial_bound ht hx hR)) _)

/-- Subcritical data before evaluating the bubble integral. -/
structure SubcriticalInput (μ : Measure Momentum) (c : ℝ) (X : ℝ → ℝ) : Prop where
  positive : ∀ t, 1/5 ≤ t → t < c → 0 < X t
  estimates : ∀ t, 1/5 ≤ t → t < c →
    ∃ B v F, HasDerivAt X v t ∧ 6 * X t ^ 2 ≤ (1 + 12*t*B)*v ∧
      FourierInput μ t (X t) B F

theorem SubcriticalInput.reduce {μ : Measure Momentum} {c : ℝ} {X : ℝ → ℝ}
    (H : SubcriticalInput μ c X) : Susceptibility c X := by
  refine ⟨H.positive, ?_⟩
  intro t ht hc
  obtain ⟨B,v,F,hv,haf,hF⟩ := H.estimates t ht hc
  have hb : 0 ≤ B := by rw [hF.parseval]; exact integral_nonneg (fun _ => sq_nonneg _)
  exact ⟨B, v, hb, hv, haf, hF.estimate (by linarith) (H.positive t ht hc)⟩

/-- Rational enclosure on the grid, from explicit Fourier and side-specific inputs.
In particular the subcritical comparison here uses the exact sine expression. -/
theorem cubic_from_fourier {μ : Measure Momentum} {L : ℕ} (hL : 2 ≤ L)
    {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (hstart : c ∈ Set.Icc a b)
    (hdct : ∀ t ∈ Set.Icc a b, c < t → 0 ≤ M t ∧ 1 - (c/t)^2 ≤ M t ^ 2)
    (hordered : ∀ y ∈ Set.Icc (4/11) (4/9), c < K y → M (K y) ≤ (U y : ℝ))
    (hf : SubcriticalInput μ c X)
    (hsub : ∀ y ∈ Set.Icc (4/11) (4/9), K y < c →
      (U y : ℝ) ≤ ((7/(6*L)) / sin (min ((L:ℝ) * arcsin (7/(6*L))) (π/2))^2)*X (K y)) :
    let I := grid L U
    c ∈ Set.Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  apply grid_interval (M := M) (X := X) (by omega)
  refine ⟨hstart, hdct, hordered, hf.reduce, ?_⟩
  intro y hy hc
  have hA : a ≤ K y := K_anti hy.1 hy.2
  have hx := hf.positive _ (show 1/5 ≤ K y by linarith [a_lower]) hc
  exact (hsub y hy hc).trans (mul_le_mul_of_nonneg_right
    (sine_cost (show (2:ℝ) ≤ L by exact_mod_cast hL)).le hx.le)

end
end FieldInterval
