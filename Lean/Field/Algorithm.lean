import Field.Executable
import Field.WaveCertificate
import Field.Thermodynamic

/-! # The row algorithm

Row 0 is the constant polynomial 1. Each row is a list of rational numbers
in ascending power order. The domain Fin L makes the input length explicit.
The cubic algorithm is executable over the rationals. Certification still
requires identification of the data and the stated physical inputs.
-/
namespace FieldInterval
open Polynomial MeasureTheory Set Walk

abbrev Table (L : ℕ) := Fin L → List ℚ

def horner (y : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: xs => a + y*horner y xs

noncomputable def poly : List ℚ → ℚ[X]
  | [] => 0
  | a :: xs => C a + X*poly xs

theorem poly_eval (y : ℚ) (xs : List ℚ) : (poly xs).eval y = horner y xs := by
  induction xs with
  | nil => simp [poly,horner]
  | cons _ xs ih => simp [poly,horner,ih]

def Encodes {L : ℕ} (T : Table L) (rows : ℕ → ℚ[X]) : Prop :=
  ∀ i : Fin L, poly (T i) = rows i.val

def evaluate {L : ℕ} (T : Table L) : ℚ → ℚ :=
  let c := Exec.coefficients L
  fun y => ∑ i : Fin L, c i.val * horner y (T i)

def cubic {L : ℕ} (T : Table L) : ℚ × ℚ :=
  if shortOrder L then rationalInterval L (fun _ => 0)
  else rationalInterval L (evaluate T)

noncomputable def higher {L : ℕ} (d : ℕ) (T : Table L) :=
  Higher.interval d L (Higher.constant d) (evaluate T)

variable {L : ℕ} {T : Table L} {rows : ℕ → ℚ[X]} {M χ : ℝ → ℝ}

theorem Encodes.eval_eq (H : Encodes T rows) (hL : 2 ≤ L) :
    evaluate T = rationalStatistic L (trialPoly L) rows := by
  funext y
  apply Finset.sum_congr rfl
  intro i _
  rw [← H i,poly_eval,← rowCoeff_eq hL i.isLt]
  rfl

theorem Encodes.cubic_eq (H : Encodes T rows) (hL : 2 ≤ L) :
    cubic T = rationalInterval L (rationalStatistic L (trialPoly L) rows) := by
  rw [cubic,H.eval_eq hL]
  split
  · rename_i h
    simp [rationalInterval,h]
  · rfl

/-- Theorem 1 in dimension three. The interval is computed from T alone. -/
theorem cubic_correct {μ : Measure Momentum} [IsProbabilityMeasure μ] (hL : 2 ≤ L)
    (ht : Encodes T rows) (laws : LatticeData 3 rows M χ (4/11) (4/9))
    (hd : Ordered (critical M) M) (hpath : PathComparison M)
    (hf : SubcriticalInput μ (critical M) χ) (hw : WaveInput μ) :
    let I := cubic T
    critical M ∈ Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  rw [ht.cubic_eq hL]
  have hs := starting_interval (critical_nonneg M) hpath hd hf hw.integrable hw.series
    hw.toWalkInput.gaussian_comparison
  have hp := trialPoly_spec hL
  exact rational_from_fourier hL hs (fun t _ => hd t) (hp.ordered hL laws.physical) hf
    (fun y hy h => (hp.subcritical hL laws.physical y hy h).1)

open Higher in
/-- Theorem 1 in higher dimensions, with an explicit constant. -/
theorem higher_correct {d : ℕ} (hL : 2 ≤ L) (hd : 4 ≤ d)
    (ht : Encodes T rows) (laws : LatticeData d rows M χ (1/3) (y₀ d))
    (hs : critical M ∈ Icc (K (y₀ d)) (K (1/3))) (ho : Ordered (critical M) M)
    (haf : Estimates d (critical M) χ) :
    let I := higher d T
    critical M ∈ Icc I.1 I.2 ∧ I.2 - I.1 ≤ (4+6*Higher.constant d)*(weight d L / L) ^ (2/3:ℝ) := by
  rw [higher, ht.eval_eq hL]
  have hp := trialPoly_spec hL
  refine higher_from_estimates (M := M) hd (by omega) hs ?_ haf ?_
  · intro y hy hc
    exact ⟨(ho _ hc).1,(ho _ hc).2,hp.ordered hL laws.physical y hy hc⟩
  · intro y hy hc
    obtain ⟨hb,hpos⟩ := hp.subcritical hL laws.physical y hy hc
    exact hb.trans (mul_le_mul_of_nonneg_right
      (sine_cost (show (2:ℝ) ≤ L by exact_mod_cast hL)).le hpos)

end FieldInterval
