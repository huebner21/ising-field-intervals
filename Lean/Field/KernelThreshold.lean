import Field.KernelBoundary

/-! # Uniqueness at the threshold

The right endpoint of the angle interval corresponds to x = 0. There
the comparison curves coincide, and the sign of the divided difference
comes from the two-sided limit in KernelBoundary.
-/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real

variable {L n i : ℕ} {w : ℝ} {Q E : ℝ[X]}

theorem threshold_angles (h : Valid L w) (ha : (L:ℝ) * arcsin w = π/2)
    (hi : i < L) :
    grid L (i+1) ∈ Set.Icc (arcsin w) (π/2) ∧ D L w i (grid L (i+1)) = 0 := by
  have he : arcsin w = grid L 1 := by
    apply mul_left_cancel₀ (show (L : ℝ) ≠ 0 by
      exact_mod_cast (show L ≠ 0 by omega))
    rw [grid_mul h.hL, Nat.cast_one, one_mul, ha]
  constructor
  · exact ⟨he.trans_le ((grid_strict h.hL).monotone (by omega)),
      ((grid_strict h.hL).monotone hi).trans_eq (grid_last h.hL)⟩
  · rw [D, grid_mul h.hL, show (↑(i+1 : ℕ) : ℝ) * π / 2 - i * π / 2 = π/2 by
      push_cast; ring, α, ha, cos_pi_div_two]
    ring

theorem last_sign (h : Valid (n+1) w) (ha : (↑(n+1 : ℕ) : ℝ) * arcsin w = π/2)
    (hf : AdmissibleAt w Q) (he : majorant (n+1) w - Q = X * E) :
    (-1 : ℝ)^n * E.eval 0 ≤ 0 := by
  obtain ⟨hl,hu⟩ := h.divided_boundary ha hf he
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_mul]
    obtain ⟨m,rfl⟩ := hn
    rw [show (↑(m+m+1 : ℕ) : ℝ) * (π/2) = m*π + π/2 by push_cast; ring,
        cos_add_pi_div_two, sin_nat_mul_pi] at hu
    simpa using hu
  · rw [hn.neg_one_pow, neg_one_mul, neg_nonpos]
    obtain ⟨m,rfl⟩ := hn
    rw [show (↑(2*m+1+1 : ℕ) : ℝ) * (π/2) = (↑(m+1 : ℕ) : ℝ) * π by push_cast; ring,
        sin_nat_mul_pi] at hl
    simpa using hl

theorem threshold_sign (h : Valid L w) (ha : (L:ℝ) * arcsin w = π/2)
    (hf : AdmissibleAt w Q) (he : majorant L w - Q = X * E)
    {r : ℝ} (hd : D L w i r = 0) (hp : point w r ∈ Set.Ioc (0:ℝ) 1) :
    (-1 : ℝ)^i * E.eval (point w r) ≤ 0 := by
  let x := point w r
  have H := congrArg (fun p : ℝ[X] => p.eval x) he
  simp only [eval_sub, eval_mul, eval_X] at H
  obtain ⟨hl,hu⟩ := hf x ⟨hp.1.le, hp.2⟩
  rcases Nat.even_or_odd i with hi | hi
  · have heq : (majorant L w).eval x = w / v w x :=
      h.lower_eq hp.2 (h.v_point r) (even_contact hi hd)
    rw [hi.neg_one_pow, one_mul]
    exact nonpos_of_mul_nonpos_right (H.symm.trans_le (sub_nonpos.mpr (heq.trans_le hl))) hp.1
  · have heq : (1-x) * (majorant L w).eval x = w :=
      (h.upper_eq hp.2 (h.v_point r) (odd_contact hi hd)).trans (cost_at ha)
    have hpos : 0 < 1-x :=
      (sub_nonneg.mpr hp.2).lt_of_ne (Ne.symm (left_ne_zero_of_mul (heq.trans_ne h.hw.ne')))
    have hle := le_of_mul_le_mul_left (hu.trans_eq heq.symm) hpos
    rw [hi.neg_one_pow, neg_one_mul, neg_nonpos]
    exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hle).trans_eq H) hp.1

theorem threshold_divided_zero (h : Valid (n+1) w)
    (ha : (↑(n+1 : ℕ) : ℝ) * arcsin w = π/2)
    (hf : AdmissibleAt w Q) (he : majorant (n+1) w - Q = X * E)
    (hd : E.natDegree < n) : E = 0 := by
  let r (i : Fin (n+1)) := grid (n+1) (i.val+1)
  let f (i : Fin (n+1)) := point w (r i)
  have hgrid (i : Fin (n+1)) := threshold_angles h ha i.isLt
  have hr (i : Fin (n+1)) : r i ∈ Set.Icc (0:ℝ) (π/2) :=
    ⟨grid_nonneg _ _, (hgrid i).1.2⟩
  have hm : StrictAnti f := by
    intro i j hij
    exact h.point_strict (hr i) (hr j)
      (grid_strict h.hL (Nat.succ_lt_succ (show i.val < j.val from hij)))
  have he0 : f (Fin.last n) = 0 := by
    change point w (grid (n+1) (n+1)) = 0
    rw [grid_last h.hL, point, cos_pi_div_two]
    simp
  have ht (i : Fin (n+1)) : f i ≤ 1 :=
    (h.point_strict.antitoneOn
      ⟨(arcsin_pos.mpr h.hw).le, (arcsin_lt_pi_div_two.mpr h.hu).le⟩
      (hr i) (hgrid i).1.1).trans_eq h.point_at
  apply Alternation.unique hm hd
  intro i
  rcases (Fin.le_last i).eq_or_lt with rfl | hi
  · rw [he0]
    exact last_sign h ha hf he
  · exact threshold_sign h ha hf he (hgrid i).2 ⟨he0.symm.trans_lt (hm hi), ht i⟩

/-- At the threshold the minimizing majorant is still unique. -/
theorem threshold_unique (hL : 2 ≤ L) (hw : 0 < w) (hu : w < 1)
    (ha : (L:ℝ) * arcsin w = π/2) (Q : ℝ[X]) (hd : Q.natDegree < L)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, w / (1 - (1 - w^2)*x) ≤ Q.eval x ∧
        (1-x)*Q.eval x ≤ w) :
    Q = majorant L w := by
  cases L with
  | zero => omega
  | succ n =>
    have h := Valid.mk hL hw hu ha.le
    have hP : AdmissibleAt w (majorant (n+1) w) := by
      intro x hx
      obtain ⟨lo,up⟩ := h.bounds hx
      exact ⟨lo,up.trans_eq (cost_at ha)⟩
    have hq : AdmissibleAt w Q := hf
    have hz : (majorant (n+1) w - Q).eval 0 = 0 := by
      rw [eval_sub, admissible_zero hP, admissible_zero hq, sub_self]
    obtain ⟨E,he⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hz)
    have He : E = 0 := by
      by_contra hn
      have hh := lt_of_le_of_lt (natDegree_sub_le (majorant (n+1) w) Q)
        (max_lt (majorant_degree hL w) hd)
      rw [he, natDegree_X_mul hn] at hh
      exact hn (threshold_divided_zero h ha hq he (by omega))
    rw [He, mul_zero] at he
    exact (sub_eq_zero.mp he).symm

end FieldInterval.Kernel
