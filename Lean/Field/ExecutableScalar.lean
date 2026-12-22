import Field.Data

/-! # Rational amplitudes for the executable trial
The recurrence computes cos(2nθ) and sin(2nθ)/sin(2θ) together. No
floating-point trigonometric evaluations or square roots are used.
-/
namespace FieldInterval.Exec
open Real

def trig (z : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 =>
    let (a,b) := trig z n
    (z*a - (1-z^2)*b, a+z*b)

theorem trig_correct {z : ℚ} {t : ℝ} (hz : (z : ℝ) = cos t) (n : ℕ) :
    ((trig z n).1 : ℝ) = cos (n*t) ∧
    ((trig z n).2 : ℝ) * sin t = sin (n*t) := by
  induction n with
  | zero => simp [trig]
  | succ n ih =>
    rw [trig]
    dsimp only
    push_cast
    rw [add_mul,one_mul, cos_add, sin_add,hz,ih.1, ← ih.2]
    have he : 1 - cos t ^ 2 = sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
    rw [he]
    constructor <;> ring

def field (L : ℕ) : ℚ := 7 / (6*L)

theorem field_eq (L : ℕ) : (field L : ℝ) = trialW L := by
  unfold field trialW; push_cast; rfl

theorem trial_valid {L : ℕ} (hL : 2 ≤ L) : Kernel.Valid L (trialW L) :=
  ⟨hL, (trial_mem hL).1, (trial_mem hL).2,
    (angle_bounds (by exact_mod_cast hL : (2:ℝ) ≤ L)).2.le⟩

def scale (L : ℕ) := 1 - field L ^ 2

def angleData (L : ℕ) := trig (1-2*(field L)^2) L

def sinSq (L : ℕ) := (1-(angleData L).1) / 2

def alphaSq (L : ℕ) := 1-sinSq L

def betaSq (L : ℕ) := (field L)^2 * sinSq L / scale L

def cross (L : ℕ) := (field L)^2 * (angleData L).2

def plusCoef (L : ℕ) := (alphaSq L + betaSq L + 2 * cross L) / 8

def minusCoef (L : ℕ) := (alphaSq L + betaSq L - 2 * cross L) / 8

def diffCoef (L : ℕ) := (betaSq L - alphaSq L) / 4

def factor (L : ℕ) := field L / sinSq L

theorem scale_eq (L : ℕ) : (scale L : ℝ) = 1 - trialW L ^ 2 := by
  unfold scale; push_cast; rw [field_eq]

variable {L : ℕ}

theorem angle_spec (hL : 2 ≤ L) :
    ((angleData L).1 : ℝ) = cos (2 * (L * arcsin (trialW L))) ∧
    ((angleData L).2 : ℝ) * sin (2 * arcsin (trialW L)) =
      sin (2 * (L * arcsin (trialW L))) := by
  rw [show 2 * (L * arcsin (trialW L)) = L * (2 * arcsin (trialW L)) by ring]
  apply trig_correct
  push_cast
  rw [field_eq,cos_two_mul_eq_one_sub,(trial_valid hL).w_sin]

theorem sinSq_eq (hL : 2 ≤ L) : (sinSq L : ℝ) = sin (L * arcsin (trialW L)) ^ 2 := by
  unfold sinSq; push_cast; rw [(angle_spec hL).1, cos_two_mul_eq_one_sub]; ring

theorem factor_eq (hL : 2 ≤ L) : (factor L : ℝ) = Kernel.cost L (trialW L) := by
  unfold factor; push_cast; rw [field_eq,sinSq_eq hL,Kernel.cost]

theorem alphaSq_eq (hL : 2 ≤ L) : (alphaSq L : ℝ) = Kernel.α L (trialW L) ^ 2 := by
  unfold alphaSq; push_cast; rw [sinSq_eq hL, Kernel.α, cos_sq']

theorem betaSq_eq (hL : 2 ≤ L) : (betaSq L : ℝ) = Kernel.β L (trialW L) ^ 2 := by
  unfold betaSq; push_cast
  rw [field_eq,sinSq_eq hL,scale_eq,Kernel.β,div_pow,mul_pow,(trial_valid hL).w_cos]

theorem cross_eq (hL : 2 ≤ L) :
    (cross L : ℝ) = Kernel.α L (trialW L) * Kernel.β L (trialW L) := by
  have H := (angle_spec hL).2
  rw [sin_two_mul, (trial_valid hL).w_sin, sin_two_mul] at H
  unfold cross; push_cast
  rw [field_eq, Kernel.α, Kernel.β, ← mul_div_assoc, eq_div_iff (trial_valid hL).cos_pos.ne']
  linear_combination trialW L / 2 * H

theorem plus_eq (hL : 2 ≤ L) :
    (plusCoef L : ℝ) = ((Kernel.α L (trialW L) + Kernel.β L (trialW L))/2)^2/2 := by
  unfold plusCoef; push_cast
  rw [alphaSq_eq hL, betaSq_eq hL, cross_eq hL]; ring

theorem minus_eq (hL : 2 ≤ L) :
    (minusCoef L : ℝ) = ((Kernel.β L (trialW L) - Kernel.α L (trialW L))/2)^2/2 := by
  unfold minusCoef; push_cast
  rw [alphaSq_eq hL, betaSq_eq hL, cross_eq hL]; ring

theorem diff_eq (hL : 2 ≤ L) :
    (diffCoef L : ℝ) = ((Kernel.α L (trialW L) + Kernel.β L (trialW L))/2) *
      ((Kernel.β L (trialW L) - Kernel.α L (trialW L))/2) := by
  unfold diffCoef; push_cast
  rw [alphaSq_eq hL, betaSq_eq hL]; ring

end FieldInterval.Exec
