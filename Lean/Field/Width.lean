import Field.Bisect
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The numerical width proof is independent of the physical assumptions. -/

namespace FieldInterval
noncomputable section

open Real

def factor (L : ℕ) := √(1 - q L ^ 2)
def loss (L : ℕ) := 5/6 * V L + 0.61 * √(V L)

theorem factor_le (L : ℕ) : factor L ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (q L)]⟩

theorem loss_nonneg {L : ℕ} (hL : 0 < L) : 0 ≤ loss L := by
  have hv := V_pos hL
  unfold loss
  positivity

theorem factor_lower {L : ℕ} (hz : z L < 0.059) : 0.95 ≤ factor L := by
  have h : 0 ≤ 1 - q L ^ 2 := by linarith [q_sq L]
  exact (Real.le_sqrt (by norm_num) h).mpr (by linarith [q_sq L])

theorem factor_gap {L : ℕ} (hz : z L < 0.059) :
    1 - factor L ≤ (36/25)/1.95 * z L := by
  have h : 0 ≤ 1 - q L ^ 2 := by linarith [q_sq L]
  have hs : factor L ^ 2 = 1 - q L ^ 2 := Real.sq_sqrt h
  nlinarith only [mul_nonneg (sub_nonneg.mpr (factor_lower hz))
    (sub_nonneg.mpr (factor_le L)), hs, q_sq L]

theorem loss_bound {L : ℕ} (hL : 0 < L) (hz : z L < 0.059) :
    loss L ≤ (5/6*d₀*0.059 + 0.61*1.073) * z L := by
  have hp := z_pos hL
  have hs : √(V L) ≤ 1.073 * z L := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    unfold V d₀
    nlinarith only [sq_nonneg (z L)]
  have hsq := mul_le_mul_of_nonneg_right hz.le hp.le
  unfold loss V d₀
  unfold V d₀ at hs
  linarith only [hsq,hs]

theorem uncut_width {L : ℕ} (hL : 0 < L) (hz : z L < 0.059)
    {A B : ℝ} (hA : A ≤ b) (hgap : B - A ≤ 0.001 * z L) :
    B + loss L - A * factor L < 0.899 * z L := by
  have ha := mul_le_mul_of_nonneg_right (hA.trans b_upper.le) (sub_nonneg.mpr (factor_le L))
  have hl := loss_bound hL hz
  unfold d₀ at hl
  have hnum :
      0.253 * ((36:ℝ)/25)/1.95 + 5/6*(1.3801*5/6)*0.059 + 0.61*1.073 =
        168088103/187200000 := by norm_num
  have ho : (168088103:ℝ)/187200000 + 0.001 < 0.899 := by norm_num
  have hh := mul_lt_mul_of_pos_right ho (z_pos hL)
  rw [← hnum] at hh
  linarith only [ha, hl, hh, hgap, factor_gap hz]

/-- Test the small-order branch using integers. -/
def shortOrder (L : ℕ) : Prop := 59^5 * L^2 ≤ 1000^5

instance (L : ℕ) : Decidable (shortOrder L) := by unfold shortOrder; infer_instance

theorem z_fifth (L : ℕ) : z L ^ 5 = ((L : ℝ)^2)⁻¹ := by
  unfold z
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg L)]
  rw [show (-2/5 : ℝ) * ↑(5 : ℕ) = -(2:ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg L),
    Real.rpow_two]

theorem shortOrder_iff {L : ℕ} (hL : 0 < L) : shortOrder L ↔ 0.059 ≤ z L := by
  have hmono : StrictMono (fun u : ℝ => u^5) := (show Odd 5 by decide).strictMono_pow
  rw [← hmono.le_iff_le (a := 0.059) (b := z L)]
  change shortOrder L ↔ (0.059:ℝ)^5 ≤ z L ^ 5
  rw [z_fifth L, ← one_div, le_div_iff₀ (by positivity)]
  have he : shortOrder L ↔ (59:ℝ)^5 * (L:ℝ)^2 ≤ 1000^5 := by
    unfold shortOrder
    norm_cast
  rw [he]
  constructor <;> intro H <;> linarith

/-- Exact, unrounded endpoints, clipped to the starting interval. -/
def interval (L : ℕ) (U : ℚ → ℚ) : ℝ × ℝ :=
  if shortOrder L then (a,b)
  else
    let p := trials L U
    (max a (K p.1 * factor L), min b (K p.2 + loss L))

theorem interval_width {L : ℕ} (hL : 0 < L) (U : ℚ → ℚ) :
    (interval L U).2 - (interval L U).1 < 0.899 * z L := by
  by_cases hs : shortOrder L
  · simp only [interval, if_pos hs]
    linarith [a_lower, b_upper, (shortOrder_iff hL).mp hs]
  · have hz := lt_of_not_ge (mt (shortOrder_iff hL).mpr hs)
    obtain ⟨_, hm, hu, _, _, hgap⟩ := trial_geometry hL U
    simp only [interval, if_neg hs]
    exact lt_of_le_of_lt (sub_le_sub (min_le_right _ _) (le_max_right _ _))
      (uncut_width hL hz (hm.trans hu) hgap)

/-- Every outward rounding with these errors preserves the claimed constant. -/
theorem rounded_width {L : ℕ} (hL : 0 < L) (U : ℚ → ℚ) {lo hi : ℝ}
    (hl : (interval L U).1 - lo ≤ 0.0005 * z L)
    (hu : hi - (interval L U).2 ≤ 0.0005 * z L) :
    hi - lo < 0.9 * (L : ℝ) ^ (-2/5 : ℝ) := by
  change hi - lo < 0.9 * z L
  linarith only [interval_width hL U, hl, hu]

end
end FieldInterval
