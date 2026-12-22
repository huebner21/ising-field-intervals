import Field.ExecutableCore
import Field.ExecutableScalar

/-! # Verified, executable exact trial polynomial

The two monic divisions in the real proof become forward coefficient
recurrences after the affine substitution. Their constant denominators
are both one, so truncation after L coefficients preserves every entry
needed by the statistic.
-/
namespace FieldInterval
open Polynomial
namespace Exec

def numerator (L : ℕ) : Vec :=
  let t := T L (scale L)
  table L (add
    (add (mul (plusCoef L) (sub one (t (L+1))))
      (mul (minusCoef L) (sub one (t (L-1)))))
    (mul (diffCoef L) (sub (t 1) (t L))))

def quotient (L : ℕ) : Vec := table L (divide (scale L) (numerator L))

def coefficients (L : ℕ) : Vec := table L (divide 1 (mul (factor L) (sub one (quotient L))))

variable {L : ℕ}

theorem numerator_spec (hL : 2 ≤ L) :
    Rep L (numerator L) ((Kernel.H L (trialW L)).comp (Kernel.scale (trialW L))) := by
  have ht := T_spec L (scale_eq L)
  unfold Kernel.H
  simp only [add_comp, mul_comp, sub_comp, C_comp, one_comp]
  exact ((((rep_one L).sub (ht (L+1))).mul (plus_eq hL)).add
    (((rep_one L).sub (ht (L-1))).mul (minus_eq hL)) |>.add
    (((ht 1).sub (ht L)).mul (diff_eq hL))).table

theorem quotient_spec (hL : 2 ≤ L) :
    Rep L (quotient L) (Kernel.F L (trialW L)) := by
  apply Rep.table
  apply (numerator_spec hL).divide (scale_eq L)
  have he : (X - C 0) * (Kernel.H L (trialW L) /ₘ (X - C 0)) = Kernel.H L (trialW L) :=
    mul_divByMonic_eq_iff_isRoot.mpr (Kernel.H_zero hL _)
  have hh := congrArg (fun p : ℝ[X] => p.comp (Kernel.scale (trialW L))) he
  simp only [mul_comp, X_comp, map_zero, sub_zero] at hh
  simpa only [Kernel.F, Kernel.scale, map_zero, sub_zero] using hh

theorem coefficients_spec (hL : 2 ≤ L) :
    Rep L (coefficients L) (Kernel.majorant L (trialW L)) := by
  apply Rep.table
  apply (((rep_one L).sub (quotient_spec hL)).mul (factor_eq hL)).divide
    (show ((1:ℚ):ℝ) = 1 by norm_num)
  apply Polynomial.funext
  intro x
  simp only [map_one,one_mul,eval_mul,eval_C,eval_sub,eval_X,eval_one]
  exact (trial_valid hL).poly_eq x

end Exec

/-- Rational coefficients of the trial, starting at index zero. -/
def rowCoeff (L j : ℕ) : ℚ := Exec.coefficients L j

/-- Exact rational polynomial, implemented by a finite support table. -/
def trialPoly (L : ℕ) : ℚ[X] := Exec.polynomial L (Exec.coefficients L)

theorem rowCoeff_eq {L j : ℕ} (_hL : 2 ≤ L) (hj : j < L) :
    rowCoeff L j = (trialPoly L).coeff j := by
  change _ = if j < L then _ else _
  rw [if_pos hj]; rfl

theorem trialPoly_eq {L : ℕ} (hL : 2 ≤ L) :
    (trialPoly L).map (algebraMap ℚ ℝ) = Kernel.majorant L (trialW L) :=
  (Exec.coefficients_spec hL).polynomial (Kernel.majorant_degree hL _)

theorem trialPoly_spec {L : ℕ} (hL : 2 ≤ L) : Trial L (trialPoly L) := by
  have h := Exec.trial_valid hL
  rw [Trial, trialPoly_eq hL, fullCost, min_eq_left h.ha]
  exact Kernel.feasible hL h.hw h.hu h.ha

end FieldInterval
