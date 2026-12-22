import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # A polynomial representation of the squared trigonometric envelope

The coefficient pair is normalized before taking the square. In particular
the polynomial makes sense even when L θ is exactly π/2.
-/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real

def cost (L : ℕ) (w : ℝ) := w / sin (L * arcsin w)^2

def α (L : ℕ) (w : ℝ) := cos (L * arcsin w)
def β (L : ℕ) (w : ℝ) := w * sin (L * arcsin w) / cos (arcsin w)

def A (L : ℕ) (w r : ℝ) :=
  α L w * sin r * cos (L * r) + β L w * cos r * sin (L * r)

def B (L : ℕ) (w r : ℝ) :=
  α L w * sin r * sin (L * r) - β L w * cos r * cos (L * r)

/-- Tₙ(1−2v), defined directly by the shifted recurrence. -/
def T : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 - 2*X
  | n+2 => 2 * (1 - 2*X) * T (n+1) - T n

theorem T_degree (n : ℕ) : (T n).natDegree ≤ n := by
  have ha : (1 - 2*X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hb : (2 * (1 - 2*X) : ℝ[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simpa using ha)
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => exact ha
  | more n h0 h1 =>
    rw [T]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add hb h1).trans (by omega))) (by omega))

theorem T_eval (n : ℕ) (r : ℝ) : (T n).eval (sin r ^ 2) = cos (2 * (n * r)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T, Real.cos_two_mul_eq_one_sub]
  | more n h0 h1 =>
    rw [T, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_sub, eval_one,
      eval_mul, eval_ofNat, eval_X, h0, h1, ← Real.cos_two_mul_eq_one_sub]
    have H (a : ℝ) : 2 * cos (2*r) * cos a - cos (a - 2*r) = cos (a + 2*r) := by
      rw [cos_sub, cos_add]; ring
    rw [show 2 * (n * r) = 2 * ((↑(n+1 : ℕ) : ℝ)*r) - 2*r by push_cast; ring, H]
    congr 1; push_cast; ring

def H (L : ℕ) (w : ℝ) : ℝ[X] :=
  C (((α L w + β L w)/2)^2 / 2) * (1 - T (L+1)) +
  C (((β L w - α L w)/2)^2 / 2) * (1 - T (L-1)) +
  C (((α L w + β L w)/2)*((β L w - α L w)/2)) * (T 1 - T L)

def scale (w : ℝ) : ℝ[X] := 1 - C (1 - w^2) * X

def F (L : ℕ) (w : ℝ) := ((H L w) /ₘ (X - C 0)).comp (scale w)

def majorant (L : ℕ) (w : ℝ) :=
  C (cost L w) * ((F L w - 1) /ₘ (X - C 1))

theorem H_degree (L : ℕ) (w : ℝ) : (H L w).natDegree ≤ L+1 := by
  have hs (n : ℕ) : (1 - T n).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (T_degree n))
  unfold H
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_C_mul_le _ _).trans (hs _)
  · exact (natDegree_C_mul_le _ _).trans ((hs _).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le ((T_degree _).trans (by omega)) ((T_degree _).trans (by omega))))

theorem majorant_degree {L : ℕ} (hL : 2 ≤ L) (w : ℝ) :
    (majorant L w).natDegree < L := by
  have hs : (scale w).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have hf : (F L w).natDegree ≤ L := by
    rw [F, natDegree_comp, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    exact (Nat.mul_le_mul (show (H L w).natDegree - 1 ≤ L by
      have := H_degree L w; omega) hs).trans (by simp)
  have hg : (F L w - 1).natDegree ≤ L :=
    (natDegree_sub_le _ _).trans (max_le hf (by simp))
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  omega

theorem H_eval {L : ℕ} (hL : 2 ≤ L) (w r : ℝ) :
    (H L w).eval (sin r ^ 2) = A L w r ^ 2 := by
  simp only [H, eval_add, eval_mul, eval_C, eval_sub, eval_one, T_eval]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ L by omega), Nat.cast_one, one_mul]
  have hcross : cos (2*r) - cos (2*(L*r)) =
      2 * sin (((L:ℝ)+1)*r) * sin (((L:ℝ)-1)*r) := by
    rw [cos_sub_cos, show (2*r + 2*(L*r))/2 = ((L:ℝ)+1)*r by ring,
      show (2*r - 2*(L*r))/2 = -(((L:ℝ)-1)*r) by ring, sin_neg]
    ring
  rw [hcross, cos_two_mul_eq_one_sub, cos_two_mul_eq_one_sub, add_mul, sub_mul, one_mul,
    sin_add, sin_sub]
  unfold A
  ring

theorem H_zero {L : ℕ} (hL : 2 ≤ L) (w : ℝ) : (H L w).eval 0 = 0 := by
  simpa [A] using H_eval hL w 0

def v (w x : ℝ) := 1 - (1 - w^2) * x

theorem F_eval {L : ℕ} (hL : 2 ≤ L) (w x r : ℝ) (hr : v w x = sin r ^ 2) :
    v w x * (F L w).eval x = A L w r ^ 2 := by
  have hp : (X - C 0) * (H L w /ₘ (X - C 0)) = H L w :=
    mul_divByMonic_eq_iff_isRoot.mpr (H_zero hL w)
  have he := congrArg (fun p : ℝ[X] => p.eval (v w x)) hp
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_zero] at he
  rw [F, eval_comp, show (scale w).eval x = v w x by simp [scale, v]]
  rw [he, hr, H_eval hL]

end FieldInterval.Kernel
