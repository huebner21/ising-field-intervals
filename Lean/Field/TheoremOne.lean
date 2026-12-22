import Field.Dimensions
import Field.CubeSupport
import Field.Reflection

/-! # Theorem 1 on the normalized momentum cubes

The remaining assumptions are about the supplied coefficient data and
the statistical-mechanics estimates. No walk, geometric comparison,
numerical quadrature, or critical exponent hypotheses are needed.
-/
namespace FieldInterval
noncomputable section
open MeasureTheory Set Real Walk

theorem cube_wave : WaveInput cubeLaw := of_reflection reflection

/-- Only the L input rows enter. The degree parameter is L = N + 1. -/
theorem theorem_one_cubic {N : ℕ} (hN : 1 ≤ N) {T : Table (N+1)} {M χ : ℝ → ℝ}
    (A : Observed 3 T M χ (4/11) (4/9)) (hd : Ordered (critical M) M) (hpath : PathComparison M)
    (hf : SpectrumInput cubeLaw (critical M) χ) :
    let I := cubic T
    critical M ∈ Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * ((N:ℝ)+1)^(-2/5:ℝ) := by
  simpa only [Nat.cast_add,Nat.cast_one] using finite_cubic (by omega) A hd hpath hf cube_wave

open Higher in
/-- The higher dimensional model is compared with the cubic model at zero field.
The cubic starting upper bound is derived, not supplied as a constant. -/
theorem theorem_one_higher {d N : ℕ} (hd : 4 ≤ d) (hN : 1 ≤ N)
    {T : Table (N+1)} {M χ M₃ χ₃ : ℝ → ℝ}
    (A : Observed d T M χ (1/3) (y₀ d))
    (ho : Ordered (critical M) M) (hp : HighTemperature d M)
    (hmono : critical M ≤ critical M₃)
    (h₃ : SpectrumInput cubeLaw (critical M₃) χ₃)
    (hf : Higher.SubcriticalInput (cubeMeasure d) (critical M) χ) :
    let I := higher d T
    critical M ∈ Icc I.1 I.2 ∧
      I.2 - I.1 ≤ (4+6*Higher.constant d)*(weight d ((N:ℝ)+1) / ((N:ℝ)+1)) ^ (2/3:ℝ) := by
  have hb : critical M₃ ≤ b :=
    start_upper (h₃.reduce cube_wave) cube_wave.integrable
      (Walk.green_bound cube_wave.series cube_wave.toWalkInput.gaussian_comparison).le
  simpa only [Nat.cast_add,Nat.cast_one] using dimensions hd (by omega) A ho hp (hmono.trans hb) hf

end
end FieldInterval
