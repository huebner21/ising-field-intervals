import Field.Dispersion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact Gaussian constants in the cubic Green estimate. -/

namespace FieldInterval
noncomputable section
open Real

theorem dispersion_small_ball {d : ℕ} (k : Fin d → ℝ) (hk : ∀ i, |k i| ≤ π) :
    320/323 * min (radiusSq k) (1/16) ≤ dispersion k := by
  have hr : 0 ≤ radiusSq k := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he := dispersion_control k hk
  apply le_of_mul_le_mul_left _ (show 0 < 1+3/20*radiusSq k by positivity)
  apply le_trans _ he
  rcases le_total (radiusSq k) (1/16) with hm|hm
  · rw [min_eq_left hm]
    nlinarith
  · rw [min_eq_right hm]
    linarith

theorem gaussian_coefficient :
    2 * (969/(1280*π)) ^ (3/2:ℝ) < 0.237 := by
  have h : (969/(1280*π)) ^ (3/2:ℝ) < 0.237 / 2 := by
    have hu : 969/(1280*π) ≤ 969/(1280*(3.14:ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d2])
    have he : ((969/(1280*π)) ^ (3/2:ℝ))^2 = (969/(1280*π))^3 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have hq := pow_le_pow_left₀ (by positivity) hu 3
    nlinarith only [he,hq]
  linarith

theorem exp_tail {n : ℝ} (hn : 1000 ≤ n) : 2*exp (-20*n/969) < 0.001/(n*√n) := by
  have hp : 0 < n := by linarith
  have hs : √n ≤ 32*(n/1000) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have he : n/1000 ≤ exp (10*n/969 - 10) := by
    linarith [Real.add_one_le_exp (10*n/969 - 10)]
  have he20 : 64000000 < exp 20 := by
    have hb : (2.7:ℝ) < exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have h := pow_lt_pow_left₀ hb (by norm_num) (by decide : (20:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have heq : exp (20*n/969) = exp 20 * (exp (10*n/969-10))^2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hh : 64000000 * (n/1000)^2 < exp (20*n/969) := by
    rw [heq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos he20
      (pow_le_pow_left₀ (by positivity) he 2) (by positivity) (by positivity)
  rw [show -20*n/969 = -(20*n/969) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left hs hp.le]

def gaussian (n : ℝ) := 2 * (969/(1280*π*n)) ^ (3/2:ℝ) + 2 * exp (-20*n/969)

theorem gaussian_bound {n : ℝ} (hn : 1000 ≤ n) : gaussian n < 0.238/(n*√n) := by
  have hp : 0 < n := by linarith
  have h1 : n ^ (3/2:ℝ) = n*√n := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hp, Real.rpow_one,
      Real.sqrt_eq_rpow]
  unfold gaussian
  rw [div_mul_eq_div_div, Real.div_rpow (by positivity) hp.le, h1, ← mul_div_assoc]
  have h := div_lt_div_of_pos_right gaussian_coefficient (show 0 < n*√n by positivity)
  apply lt_of_lt_of_eq (add_lt_add h (exp_tail hn))
  rw [← add_div]
  norm_num

end
end FieldInterval
