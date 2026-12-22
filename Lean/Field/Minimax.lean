import Field.Comparison
import Field.KernelThreshold
import Field.KernelRational

/-! # The complete two-branch minimax formula

Theorem 2 is given by minimax, unique_iff and minimax_rational.
For parameters above the threshold, large_family exhibits a nontrivial
interval of distinct optimal polynomials.
-/
noncomputable section
namespace FieldInterval
open Polynomial Real
variable {L : ℕ} {u w : ℝ}

def fullCost (L : ℕ) (w : ℝ) :=
  w / sin (min ((L:ℝ)*arcsin w) (π/2))^2

def threshold (L : ℕ) := sin (π / (2 * (L:ℝ)))

theorem threshold_data (hL : 2 ≤ L) :
    0 < threshold L ∧ threshold L < 1 ∧ (L:ℝ) * arcsin (threshold L) = π/2 := by
  have hn : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have ht : 0 < π / (2 * (L:ℝ)) := by positivity
  have hu : π / (2 * (L:ℝ)) < π/2 :=
    div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have he : arcsin (threshold L) = π / (2 * (L:ℝ)) :=
    arcsin_sin (by linarith [pi_pos]) hu.le
  refine ⟨arcsin_pos.mp (he.symm ▸ ht), arcsin_lt_pi_div_two.mp (he.trans_lt hu), ?_⟩
  rw [he]; field_simp

theorem small_angle (hL : 2 ≤ L) (hw : 0 < w) (hu : w < threshold L) :
    (L:ℝ) * arcsin w < π/2 := by
  obtain ⟨_,hs,he⟩ := threshold_data hL
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  exact (mul_lt_mul_of_pos_left (arcsin_lt_arcsin (by linarith) hu hs.le) hp).trans_eq he

theorem small_cost (hL : 2 ≤ L) (hw : 0 < w) (hu : w ≤ threshold L) :
    fullCost L w = Kernel.cost L w := by
  have ha : (L:ℝ) * arcsin w ≤ π/2 := by
    rcases hu.eq_or_lt with rfl | hu
    · exact (threshold_data hL).2.2.le
    · exact (small_angle hL hw hu).le
  rw [fullCost, min_eq_left ha, Kernel.cost]

theorem large_cost (hL : 2 ≤ L) (hw : threshold L ≤ w) :
    fullCost L w = w := by
  have ha : π/2 ≤ (L:ℝ) * arcsin w :=
    (threshold_data hL).2.2.symm.trans_le
      (mul_le_mul_of_nonneg_left (arcsin_le_arcsin hw) (Nat.cast_nonneg _))
  simp [fullCost, min_eq_right ha]

/-- The gap after scaling dominates the linear perturbation on the whole interval. -/
theorem kernel_gap (hp : 0 < u) (hw : u ≤ w) (hu : w ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    w * (w^2-u^2) * x ≤ w/u * R u x - R w x := by
  have hw' := hp.trans_le hw
  have hp' := hw.trans hu
  have hv := denom_pos hp hp' hx.2
  have hv' := denom_pos hw' hu hx.2
  have h1 : 1 - (1-u^2)*x ≤ 1 :=
    sub_le_self _ (mul_nonneg (by nlinarith) hx.1)
  have h2 : 1 - (1-w^2)*x ≤ 1 :=
    sub_le_self _ (mul_nonneg (by nlinarith) hx.1)
  have he : w/u * R u x - R w x =
      (w * (w^2-u^2) * x) / ((1-(1-u^2)*x) * (1-(1-w^2)*x)) := by
    unfold R
    rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne', div_sub_div _ _ hv.ne' hv'.ne']
    ring
  rw [he, le_div_iff₀ (mul_pos hv hv')]
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hw'.le
    (by nlinarith)) hx.1) ((mul_le_of_le_one_right hv.le h2).trans h1)

def scaledMajorant (L : ℕ) (w ε : ℝ) : ℝ[X] :=
  C (w / threshold L) * Kernel.majorant L (threshold L) - C ε * X

theorem large_family (hL : 2 ≤ L) (hw : threshold L ≤ w) (hu : w ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ w * (w^2 - threshold L ^ 2)) :
    CostBound L w w (scaledMajorant L w ε) := by
  obtain ⟨hp,hs,ha⟩ := threshold_data hL
  have hq : CostBound L (threshold L) (threshold L) (Kernel.majorant L (threshold L)) := by
    have H := Kernel.feasible hL hp hs ha.le
    rw [Kernel.cost_at ha] at H
    exact H
  have hmul := div_nonneg (hp.trans_le hw).le hp.le
  constructor
  · apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt ((natDegree_C_mul_le _ _).trans_lt hq.1)
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega)
  intro x hx
  obtain ⟨hl,hr⟩ := hq.2 x hx
  rw [scaledMajorant, eval_sub, eval_mul, eval_C, eval_mul, eval_C, eval_X]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hmul,
      (mul_le_mul_of_nonneg_right he hx.1).trans (kernel_gap hp hw hu hx)]
  · have hh := mul_le_mul_of_nonneg_left hr hmul
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    linarith only [hh, mul_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg hε hx.1)]

theorem large_exists (hL : 2 ≤ L) (hw : threshold L ≤ w) (hu : w ≤ 1) :
    ∃ P, CostBound L w w P := by
  have hp := (threshold_data hL).1
  exact ⟨_, large_family hL hw hu le_rfl (mul_nonneg (hp.trans_le hw).le (by nlinarith))⟩

theorem large_nonunique (hL : 2 ≤ L) (hw : threshold L < w) (hu : w ≤ 1) :
    ∃ P Q, CostBound L w w P ∧ CostBound L w w Q ∧ P ≠ Q := by
  let ε := w * (w^2 - threshold L ^ 2)
  have hp := (threshold_data hL).1
  have hε : 0 < ε := mul_pos (hp.trans hw) (by nlinarith)
  refine ⟨_, _, large_family hL hw.le hu (le_refl 0) hε.le,
    large_family hL hw.le hu hε.le le_rfl, ?_⟩
  intro he
  have hh := congrArg (fun p : ℝ[X] => p.eval 1) he
  simp only [scaledMajorant, eval_sub, eval_mul, eval_C, eval_X] at hh
  linarith

theorem least_large (hL : 2 ≤ L) (hw : threshold L ≤ w) (hu : w ≤ 1) :
    IsLeast {c | ∃ P, CostBound L w c P} w := by
  refine ⟨large_exists hL hw hu, ?_⟩
  rintro c ⟨P,hP⟩
  exact cost_at_zero hP

/-- Sharp cost and attainment for every allowed parameter. -/
theorem minimax (hL : 2 ≤ L) (hw : 0 < w) (hu : w ≤ 1) :
    IsLeast {c | ∃ P, CostBound L w c P} (fullCost L w) := by
  rcases lt_or_ge w (threshold L) with hl | hl
  · rw [small_cost hL hw hl.le]
    exact least_small hL hw (hl.trans (threshold_data hL).2.1) (small_angle hL hw hl)
  · rw [large_cost hL hl]
    exact least_large hL hl hu

/-- The endpoint is included in the uniqueness regime. -/
theorem unique_iff (hL : 2 ≤ L) (hw : 0 < w) (hu : w ≤ 1) :
    (∃! P, CostBound L w (fullCost L w) P) ↔ w ≤ threshold L := by
  constructor
  · intro hn
    by_contra! h
    rw [large_cost hL h.le] at hn
    obtain ⟨P,Q,hP,hQ,hne⟩ := large_nonunique hL h hu
    exact hne (hn.unique hP hQ)
  · intro hl
    have hs := hl.trans_lt (threshold_data hL).2.1
    rw [small_cost hL hw hl]
    rcases hl.eq_or_lt with he | hl
    · have ha : (L:ℝ) * arcsin w = π/2 := by rw [he, (threshold_data hL).2.2]
      refine ⟨Kernel.majorant L w, Kernel.feasible hL hw hs ha.le, ?_⟩
      intro Q hQ
      rw [Kernel.cost_at ha] at hQ
      exact Kernel.threshold_unique hL hw hs ha Q hQ.1 hQ.2
    · have ha := small_angle hL hw hl
      exact ⟨Kernel.majorant L w, Kernel.feasible hL hw hs ha.le,
        fun _ hQ => unique_small hL hw hs ha hQ le_rfl⟩

/-- The unique optimizer is the image of a polynomial over the rationals
when the parameter is rational. -/
theorem minimax_rational (hL : 2 ≤ L) (hw : 0 < w) (hu : w ≤ threshold L)
    (hq : ∃ q : ℚ, (q : ℝ) = w) :
    ∃ p : ℚ[X], CostBound L w (fullCost L w) (p.map (algebraMap ℚ ℝ)) := by
  have hs := hu.trans_lt (threshold_data hL).2.1
  have ha : (L:ℝ) * arcsin w ≤ π/2 := by
    rcases hu.eq_or_lt with he | hl
    · rw [he, (threshold_data hL).2.2]
    · exact (small_angle hL hw hl).le
  obtain ⟨p,hp⟩ := Kernel.rational hL hw hs ha hq
  refine ⟨p, ?_⟩
  rw [hp, small_cost hL hw hu]
  exact Kernel.feasible hL hw hs ha

end FieldInterval
