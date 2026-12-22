import Field.KernelFeasible

/-! # Locating the alternating contacts by scalar intermediate values -/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real

variable {L i : ℕ} {w r : ℝ}

def grid (L i : ℕ) := ((i : ℝ) * π / 2) / L

/-- Rotating by i quarter-turns makes the sign test the same for both parities. -/
def D (L : ℕ) (w : ℝ) (i : ℕ) (r : ℝ) :=
  α L w * sin r * sin (L * r - i * π / 2) -
  β L w * cos r * cos (L * r - i * π / 2)

theorem even_contact (he : Even i) (hd : D L w i r = 0) : B L w r = 0 := by
  obtain ⟨n, rfl⟩ := he
  unfold D at hd
  rw [show (↑(n+n : ℕ) : ℝ) * π / 2 = n * π by push_cast; ring, sin_sub, cos_sub,
      sin_nat_mul_pi, cos_nat_mul_pi] at hd
  have hn : (-1 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (mul_eq_zero.mp (show B L w r * (-1:ℝ)^n = 0 from ?_)).resolve_right hn
  unfold B
  linear_combination hd

theorem odd_contact (ho : Odd i) (hd : D L w i r = 0) : A L w r = 0 := by
  obtain ⟨n, rfl⟩ := ho
  unfold D at hd
  rw [show (↑(2*n+1 : ℕ) : ℝ) * π / 2 = n * π + π/2 by push_cast; ring, sin_sub, cos_sub,
      sin_add_pi_div_two, cos_add_pi_div_two, sin_nat_mul_pi, cos_nat_mul_pi] at hd
  have hn : (-1 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (mul_eq_zero.mp (show A L w r * (-1:ℝ)^n = 0 from ?_)).resolve_right hn
  unfold A
  linear_combination -hd

theorem grid_strict (hL : 2 ≤ L) : StrictMono (grid L) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  intro i j hij
  exact div_lt_div_of_pos_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast hij) pi_pos) (by norm_num)) hL'

theorem grid_last (hL : 2 ≤ L) : grid L L = π/2 := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold grid
  field_simp

theorem grid_mul (hL : 2 ≤ L) (i : ℕ) : L * grid L i = i * π / 2 := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [grid, mul_div_cancel₀ _ hL'.ne']

theorem grid_nonneg (L i : ℕ) : 0 ≤ grid L i := by unfold grid; positivity

theorem grid_first (hL : 2 ≤ L) (ha : (L:ℝ) * arcsin w < π/2) :
    arcsin w < grid L 1 := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [grid, Nat.cast_one, one_mul, lt_div_iff₀ hL', mul_comm]
  exact ha

theorem Valid.locate (h : Valid L w) (ha : (L:ℝ) * arcsin w < π/2) (hi : i < L) :
    ∃ r ∈ Set.Ioo (grid L i) (grid L (i+1)), D L w i r = 0 := by
  have hα : 0 < α L w :=
    cos_pos_of_mem_Ioo ⟨by linarith [h.angle_pos, pi_pos], ha⟩
  have hc : Continuous (D L w i) := by unfold D; fun_prop
  have hm := grid_strict h.hL
  have he := grid_last h.hL
  have hb : grid L i < π/2 := (hm hi).trans_eq he
  have hcp : 0 < cos (grid L i) :=
    cos_pos_of_mem_Ioo ⟨by linarith [grid_nonneg L i, pi_pos], hb⟩
  have h0 : D L w i (grid L i) < 0 := by
    rw [D, grid_mul h.hL, sub_self, sin_zero, cos_zero, mul_zero, mul_one]
    exact sub_neg.mpr (mul_pos h.beta_pos hcp)
  have he' : grid L (i+1) ≤ π/2 := (hm.monotone hi).trans_eq he
  have hsp : 0 < sin (grid L (i+1)) :=
    sin_pos_of_pos_of_lt_pi ((grid_nonneg L i).trans_lt (hm (Nat.lt_succ_self _)))
      (by linarith [pi_pos])
  have h1 : 0 < D L w i (grid L (i+1)) := by
    rw [D, grid_mul h.hL, show (↑(i+1 : ℕ) : ℝ) * π / 2 - i * π / 2 = π/2 by
      push_cast; ring, sin_pi_div_two, cos_pi_div_two, mul_one, mul_zero, sub_zero]
    exact mul_pos hα hsp
  exact intermediate_value_Ioo (hm (Nat.lt_succ_self _)).le hc.continuousOn ⟨h0,h1⟩

theorem Valid.angle_exists (h : Valid L w) (ha : (L:ℝ) * arcsin w < π/2)
    (i : Fin (L+1)) :
    ∃ r, D L w i.val r = 0 ∧ grid L i.val ≤ r ∧ r < grid L (i.val+1) ∧
      (i.val = 0 → r = arcsin w) ∧ (i.val = L → r = π/2) := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · refine ⟨arcsin w, ?_, ?_, ?_, fun _ => rfl, fun hl => ?_⟩
    · simpa only [D, h0, Nat.cast_zero, zero_mul, zero_div, sub_zero, B] using h.B_at
    · simpa [grid, h0] using (arcsin_pos.mpr h.hw).le
    · rw [h0]; exact grid_first h.hL ha
    · have := h.hL; omega
  by_cases hl : i.val = L
  · refine ⟨grid L L, ?_, by rw [hl], ?_, fun hf => (h0 hf).elim, fun _ => grid_last h.hL⟩
    · rw [hl, D, grid_mul h.hL, sub_self, grid_last h.hL, sin_zero, cos_pi_div_two]
      ring
    · rw [hl]; exact grid_strict h.hL (Nat.lt_succ_self _)
  obtain ⟨r, hr, hz⟩ := h.locate ha (show i.val < L by omega)
  exact ⟨r, hz, hr.1.le, hr.2, fun hf => (h0 hf).elim, fun hf => (hl hf).elim⟩

theorem Valid.point_strict (h : Valid L w) : StrictAntiOn (point w) (Set.Icc 0 (π/2)) := by
  intro r hr t ht hrt
  have hc := cos_lt_cos_of_nonneg_of_le_pi hr.1 (by linarith [ht.2, pi_pos]) hrt
  have hn : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
  exact div_lt_div_of_pos_right (by nlinarith) h.spos

end FieldInterval.Kernel
