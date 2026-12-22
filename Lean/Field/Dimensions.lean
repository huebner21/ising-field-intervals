import Field.FiniteRows
import Field.HigherCube

/-! # Starting enclosures in higher dimensions and an instantiation on
normalized Lebesgue measure. The comparison with the cubic critical
temperature and the high-temperature path estimate are external inputs. -/
namespace FieldInterval.Higher
noncomputable section
open Real MeasureTheory Set

def HighTemperature (d : ℕ) (M : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → (2*d-1)*tanh t < 1 →
    ∀ h : ℝ, 0 < h → M t ≤ h * (1 + 2*d*tanh t / (1-(2*d-1)*tanh t))

theorem below_start {d : ℕ} (hd : 4 ≤ d) {t : ℝ} (ht : t < K (y₀ d)) :
    (2*d-1)*tanh t < 1 := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h : 0 < (d:ℝ)-1 := by linarith
  have h0 : 0 < (d:ℝ) := by linarith
  unfold K y₀ at ht
  push_cast at ht
  rw [log_pow] at ht
  push_cast at ht
  have he := Real.exp_lt_exp.mpr (show t+t < log (((d:ℝ)-1)/d)⁻¹ by
    rw [log_inv]; linarith)
  rw [exp_add,exp_log (by positivity),inv_div, lt_div_iff₀ h] at he
  rw [Real.tanh_eq,Real.exp_neg,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have hp := Real.exp_pos t
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [show exp t * (1 * (exp t + (exp t)⁻¹)) = exp t * exp t + 1 by
    rw [one_mul,mul_add,mul_inv_cancel₀ hp.ne']]
  rw [show exp t * ((2*d-1)*(exp t - (exp t)⁻¹)) =
    (2*d-1)*(exp t*exp t-1) by
      rw [mul_left_comm, mul_sub,mul_inv_cancel₀ hp.ne']]
  linarith

theorem starting {d : ℕ} (hd : 4 ≤ d) {M : ℝ → ℝ}
    (ho : Ordered (critical M) M) (hp : HighTemperature d M)
    (hu : critical M ≤ b) : critical M ∈ Icc (K (y₀ d)) (K (1/3)) := by
  constructor
  · by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    have hc := critical_nonneg M
    have hn := hc.trans_lt ht
    obtain ⟨hm,hb⟩ := ho t ht
    have hlt : critical M/t < 1 := (div_lt_iff₀ hn).mpr (by linarith)
    have hlo := div_nonneg hc hn.le
    have hm' : 0 < M t := by nlinarith
    let D := 1 + 2*d*tanh t / (1-(2*d-1)*tanh t)
    have he : ∀ u, 0 < u → M t ≤ u*D := hp t hn (below_start hd ht')
    have hD : 0 < D := by linarith [he 1 one_pos]
    have hsmall := he (M t/(2*D)) (by positivity)
    have hx : M t/(2*D)*D = M t/2 := by field_simp
    linarith
  · refine hu.trans ?_
    unfold b K
    have h := Real.log_le_log (by norm_num : (0:ℝ) < ((1/3:ℚ):ℝ))
      (by norm_num : ((1/3:ℚ):ℝ) ≤ ((4/11:ℚ):ℝ))
    linarith

theorem dimensions {d L : ℕ} {T : Table L} {M χ : ℝ → ℝ}
    (hd : 4 ≤ d) (hL : 2 ≤ L) (A : Observed d T M χ (1/3) (y₀ d))
    (ho : Ordered (critical M) M) (hp : HighTemperature d M)
    (hu : critical M ≤ b) (hf : SubcriticalInput (cubeMeasure d) (critical M) χ) :
    let I := higher d T
    critical M ∈ Icc I.1 I.2 ∧ I.2 - I.1 ≤ (4+6*constant d)*(weight d L / L) ^ (2/3:ℝ) := by
  have hs := starting hd ho hp hu
  refine higher_from_cube (M := M) (U := evaluate T) hd (by omega) hs ?_ hf ?_
  · intro y hy hc
    obtain ⟨_,_,a⟩ := A y hy
    exact ⟨(ho _ hc).1,(ho _ hc).2,(a.stat hL).1⟩
  · intro y hy hc
    obtain ⟨_,_,a⟩ := A y hy
    obtain ⟨hb,hpos⟩ := (a.stat hL).2 hc
    exact hb.trans (mul_le_mul_of_nonneg_right
      (sine_cost (show (2:ℝ) ≤ L by exact_mod_cast hL)).le hpos)

end
end FieldInterval.Higher
