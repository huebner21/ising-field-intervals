import Field.Wave
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Independent cosine coordinates. The one-coordinate integral is evaluated
by the reduction formula for powers of cosine. -/
namespace FieldInterval.Walk
noncomputable section

open MeasureTheory Real Finset

def axis (n : ℕ) := 2^n * (∫ t in -π..π, cos t ^ n) / (2*π)

theorem axis_step (n : ℕ) : axis (n+2) = 4*((n:ℝ)+1)/(n+2)*axis n := by
  unfold axis
  rw [integral_cos_pow]
  simp only [sin_neg,sin_pi,neg_zero,mul_zero,sub_zero,zero_div,zero_add,pow_add]
  ring

theorem axis_even (n : ℕ) : axis (2*n) = n.centralBinom := by
  induction n with
  | zero =>
    simp [axis]
    field_simp
    ring
  | succ n ih =>
    rw [Nat.mul_succ,axis_step,ih]
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at h ⊢
    field_simp
    linarith only [h]

theorem axis_odd (n : ℕ) : axis (2*n+1) = 0 := by
  induction n with
  | zero => simp [axis,integral_cos]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,axis_step,ih,mul_zero]

theorem paired_binom {n k : ℕ} (h : k ≤ n) :
    (2*n).choose (2*k) * k.centralBinom * (n-k).centralBinom =
      n.centralBinom * (n.choose k)^2 := by
  have hc : ∀ j : ℕ, j.centralBinom * j.factorial ^ 2 = (2*j).factorial := by
    intro j
    have hh := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
    rw [show 2*j-j = j by omega] at hh
    rw [Nat.centralBinom_eq_two_mul_choose,sq,← mul_assoc,hh]
  have h2 := Nat.choose_mul_factorial_mul_factorial (show 2*k ≤ 2*n by omega)
  rw [show 2*n-2*k = 2*(n-k) by omega] at h2
  apply mul_right_cancel₀ (show k.factorial^2 * (n-k).factorial^2 ≠ 0 by positivity)
  calc
    _ = (2*n).choose (2*k) * (k.centralBinom*k.factorial^2) *
          ((n-k).centralBinom*(n-k).factorial^2) := by ring
    _ = (2*n).factorial := by rw [hc,hc,h2]
    _ = n.centralBinom * (n.choose k*k.factorial*(n-k).factorial)^2 := by
      rw [Nat.choose_mul_factorial_mul_factorial h,hc]
    _ = _ := by ring

private theorem sum_even (n : ℕ) (f : ℕ → ℝ) (hz : ∀ k, k < n → f (2*k+1) = 0) :
    ∑ i ∈ range (2*n+1), f i = ∑ i ∈ range (n+1), f (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, sum_range_succ, sum_range_succ,
      hz n (by omega), add_zero, ih (fun k hk => hz k (by omega)), sum_range_succ _ (n+1)]
    rw [show 2*n+1+1 = 2*(n+1) by omega]

def Factors (μ : Measure Momentum) (A B : Momentum → ℝ) : Prop :=
  ∀ i j : ℕ, (∫ k, A k ^ i * B k ^ j ∂μ) = (∫ k, A k ^ i ∂μ) * axis j

variable {μ : Measure Momentum} [IsProbabilityMeasure μ]

theorem pair_even {A B : Momentum → ℝ} (hA : Continuous A) (hB : Continuous B)
    (ha : ∀ k, |A k| ≤ 4) (hb : ∀ k, |B k| ≤ 4) (hm : Factors μ A B)
    (d : ℕ → ℝ) (hd : ∀ n : ℕ, (∫ k, A k ^ (2*n) ∂μ) = n.centralBinom*d n) (n : ℕ) :
    (∫ k, (A k+B k)^(2*n) ∂μ) =
      n.centralBinom * ∑ i ∈ range (n+1), (n.choose i : ℝ)^2 * d i := by
  have hi : ∀ i j : ℕ, Integrable (fun k => A k ^ i * B k ^ j) μ := by
    intro i j
    have hc : Continuous (fun k => A k ^ i * B k ^ j) := by fun_prop
    apply (integrable_const ((4:ℝ)^i*4^j)).mono' hc.aestronglyMeasurable
    filter_upwards with k
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha k) i)
      (pow_le_pow_left₀ (abs_nonneg _) (hb k) j) (by positivity) (by positivity)
  simp_rw [add_pow]
  rw [integral_finset_sum _ (fun i _ => (hi i (2*n-i)).mul_const ((2*n).choose i : ℝ))]
  unfold Factors at hm
  simp_rw [integral_mul_const,hm]
  rw [sum_even n,Finset.mul_sum]
  · apply sum_congr rfl
    intro i hi'
    have h := mem_range_succ_iff.mp hi'
    rw [show 2*n-2*i = 2*(n-i) by omega,axis_even,hd]
    have hc := congrArg (Nat.cast : ℕ → ℝ) (paired_binom h)
    push_cast at hc
    linarith only [congrArg (fun r : ℝ => r*d i) hc]
  · intro k hk
    rw [show 2*n-(2*k+1) = 2*(n-k-1)+1 by omega,axis_odd,mul_zero,zero_mul]

def coord (i : Fin 3) (k : Momentum) := 2*cos (k i)

theorem coord_bound (i : Fin 3) (k : Momentum) : |coord i k| ≤ 2 := by
  unfold coord
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

def plane (k : Momentum) := coord 0 k + coord 1 k

theorem coord_continuous (i : Fin 3) : Continuous (coord i) := by unfold coord; fun_prop

theorem plane_bound (k : Momentum) : |plane k| ≤ 4 := by
  unfold plane
  exact (abs_add_le _ _).trans (by linarith [coord_bound 0 k,coord_bound 1 k])

theorem plane_moment
    (h0 : ∀ i : ℕ, (∫ k, coord 0 k ^ i ∂μ) = axis i)
    (h1 : Factors μ (coord 0) (coord 1)) (n : ℕ) :
    (∫ k, plane k ^ (2*n) ∂μ) = (n.centralBinom:ℝ) * n.centralBinom := by
  have he := pair_even (coord_continuous _) (coord_continuous _)
    (fun k => (coord_bound 0 k).trans (by norm_num)) (fun k => (coord_bound 1 k).trans (by norm_num))
    h1 (fun _ => 1) (fun i => by rw [h0,axis_even,mul_one]) n
  have hs := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose_sq n)
  push_cast at hs
  unfold plane
  simpa only [mul_one,hs,Nat.centralBinom_eq_two_mul_choose] using he

theorem cube_moment
    (h0 : ∀ i : ℕ, (∫ k, coord 0 k ^ i ∂μ) = axis i)
    (h1 : Factors μ (coord 0) (coord 1))
    (h2 : Factors μ plane (coord 2)) (n : ℕ) :
    (∫ k, wave k ^ (2*n) ∂μ) = returnProb n := by
  have he := pair_even ((coord_continuous 0).add (coord_continuous 1)) (coord_continuous 2)
    plane_bound (fun k => (coord_bound 2 k).trans (by norm_num))
    h2 (fun i => i.centralBinom) (plane_moment h0 h1) n
  have hw : ∀ k, wave k = (plane k + coord 2 k)/6 := by
    intro k
    simp [wave,dispersion,plane,coord, Fin.sum_univ_succ]
    ring
  simp_rw [hw,div_pow]
  rw [integral_div, pow_mul]
  change (∫ k, (plane k + coord 2 k) ^ (2*n) ∂μ) / ((6:ℝ)^2)^n = _
  change (∫ k, (plane k + coord 2 k) ^ (2*n) ∂μ) = _ at he
  rw [he]
  unfold returnProb row
  push_cast
  norm_num

end
end FieldInterval.Walk
