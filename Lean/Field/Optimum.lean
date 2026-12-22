import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Optimizing the comparison factor over the field parameter

With a = 1/L and z = L arcsin(w), the scaled first branch is
(sin(a z)/a) / sin(z)^2. We include the limiting case a = 0 by continuity.
The derivative numerator has strictly positive second derivative on (0,π/2).
-/

noncomputable section

open Real Set Filter
open scoped Topology
namespace FieldInterval.Optimum

/-- The two branches of the sharp comparison factor. -/
def cost (L : ℕ) (w : ℝ) : ℝ :=
  w / sin (min ((L : ℝ) * arcsin w) (π / 2)) ^ 2

def minimum (L : ℕ) : ℝ := sInf (cost L '' Ioc (0 : ℝ) 1)

private def G (a x : ℝ) : ℝ := if a = 0 then x else sin (a*x) / a

private def F (a x : ℝ) : ℝ := G a x / sin x ^ 2

private def H (a x : ℝ) : ℝ := cos (a*x) * sin x - 2 * G a x * cos x

private def H' (a x : ℝ) : ℝ :=
  (2 - a^2) * G a x * sin x - cos (a*x) * cos x

private def H'' (a x : ℝ) : ℝ :=
  (3 - a^2) * cos (a*x) * sin x + 2 * G a x * cos x

variable {a x z : ℝ} {L : ℕ}

private theorem G_deriv (a x : ℝ) : HasDerivAt (G a) (cos (a*x)) x := by
  by_cases ha : a = 0
  · subst a
    rw [show G 0 = fun t => t by ext; simp [G]]
    simpa using hasDerivAt_id' x
  · have hh : G a = fun t => sin (a*t) / a := by ext; simp [G, ha]
    rw [hh]
    refine ((((hasDerivAt_id' x).const_mul a).sin).div_const a).congr_deriv ?_
    field_simp

private theorem cos_deriv (a x : ℝ) :
    HasDerivAt (fun t => cos (a*t)) (-(a^2) * G a x) x := by
  refine (((hasDerivAt_id' x).const_mul a).cos).congr_deriv ?_
  by_cases ha : a = 0
  · simp [ha]
  · simp only [G, if_neg ha]
    field_simp


private theorem H_deriv (a x : ℝ) : HasDerivAt (H a) (H' a x) x := by
  refine (((cos_deriv a x).fun_mul (hasDerivAt_sin x)).fun_sub
    (((G_deriv a x).const_mul 2).fun_mul (hasDerivAt_cos x))).congr_deriv ?_
  unfold H'
  ring

private theorem H'_deriv (a x : ℝ) : HasDerivAt (H' a) (H'' a x) x := by
  refine ((((G_deriv a x).const_mul (2-a^2)).fun_mul (hasDerivAt_sin x)).fun_sub
    ((cos_deriv a x).fun_mul (hasDerivAt_cos x))).congr_deriv ?_
  unfold H''
  ring

private theorem F_deriv (a : ℝ) (hx : x ∈ Ioc (0 : ℝ) (π/2)) :
    HasDerivAt (F a) (H a x / sin x ^ 3) x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  refine ((G_deriv a x).fun_div ((hasDerivAt_sin x).fun_pow 2) (pow_pos hs _).ne').congr_deriv ?_
  unfold H
  norm_num
  field_simp


private theorem scaled_angle (ha : a ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) (π/2)) :
    a*x ∈ Ico (0 : ℝ) (π/2) :=
  ⟨mul_nonneg ha.1 hx.1.le, (mul_lt_of_lt_one_left hx.1 ha.2).trans_le hx.2⟩

private theorem cos_pos (ha : a ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) (π/2)) :
    0 < cos (a*x) :=
  cos_pos_of_mem_Ioo ⟨by linarith [(scaled_angle ha hx).1, pi_pos], (scaled_angle ha hx).2⟩

private theorem G_pos (ha : a ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) (π/2)) :
    0 < G a x := by
  rcases ha.1.eq_or_lt with he|ha'
  · simpa [G, ← he] using hx.1
  rw [G, if_neg ha'.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos ha' hx.1)
    (by linarith [(scaled_angle ha hx).2, pi_pos])) ha'

private theorem H'_strict (ha : a ∈ Ico (0 : ℝ) 1) :
    StrictMonoOn (H' a) (Icc 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (H'_deriv a x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(H'_deriv a x).deriv, H'']
  have hi : x ∈ Ioc (0 : ℝ) (π/2) := ⟨hx.1, hx.2.le⟩
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (show x < π by linarith [hx.2, pi_pos])
  have hg := G_pos ha hi
  have hc := cos_pos ha hi
  have hcx := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have h : 0 < 3 - a ^ 2 := by nlinarith [ha.1, ha.2]
  positivity

private def Crossing (f : ℝ → ℝ) (z : ℝ) : Prop :=
  z ∈ Ioo (0 : ℝ) (π/2) ∧ f z = 0 ∧
  (∀ t ∈ Ioo (0 : ℝ) z, f t < 0) ∧ (∀ t ∈ Ioo z (π/2), 0 < f t)

private theorem crossing_exists (ha : a ∈ Ico (0 : ℝ) 1) :
    ∃ z, Crossing (H a) z := by
  have hp : (0 : ℝ) < π/2 := by positivity
  have he : π/2 ∈ Ioc (0 : ℝ) (π/2) := ⟨hp, le_rfl⟩
  have h0 : H a 0 = 0 := by simp [H, G]
  have htop : 0 < H a (π/2) := by simpa [H] using cos_pos ha he
  have h'0 : H' a 0 < 0 := by simp [H']
  have h'top : 0 < H' a (π/2) := by
    have hh : 0 < 2 - a^2 := by nlinarith [ha.1, ha.2]
    simpa [H'] using mul_pos hh (G_pos ha he)
  have hc : Continuous (H a) := continuous_iff_continuousAt.mpr fun t => (H_deriv a t).continuousAt
  have hc' : Continuous (H' a) := continuous_iff_continuousAt.mpr fun t => (H'_deriv a t).continuousAt
  obtain ⟨u, hu, huz⟩ := intermediate_value_Ioo hp.le hc'.continuousOn
    (show (0 : ℝ) ∈ Ioo (H' a 0) (H' a (π/2)) from ⟨h'0, h'top⟩)
  have hum : u ∈ Icc (0 : ℝ) (π/2) := ⟨hu.1.le, hu.2.le⟩
  have hdec : StrictAntiOn (H a) (Icc 0 u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(H_deriv a t).deriv, ← huz]
    exact H'_strict ha ⟨ht.1.le, (ht.2.trans hu.2).le⟩ hum ht.2
  have hinc : StrictMonoOn (H a) (Icc u (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(H_deriv a t).deriv, ← huz]
    exact H'_strict ha hum ⟨(hu.1.trans ht.1).le, ht.2.le⟩ ht.1
  have hneg (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) u) : H a t < 0 :=
    (hdec ⟨le_rfl, hu.1.le⟩ ⟨ht.1.le, ht.2⟩ ht.1).trans_eq h0
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hu.2.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (H a u) (H a (π/2)) from ⟨hneg u ⟨hu.1, le_rfl⟩, htop⟩)
  have hzm : z ∈ Icc u (π/2) := ⟨hz.1.le, hz.2.le⟩
  refine ⟨z, ⟨hu.1.trans hz.1, hz.2⟩, hz0, ?_, ?_⟩
  · intro t ht
    rcases le_or_gt t u with h|h
    · exact hneg t ⟨ht.1, h⟩
    exact (hinc ⟨h.le, (ht.2.trans hz.2).le⟩ hzm ht.2).trans_eq hz0
  · intro t ht
    exact hz0.symm.trans_lt (hinc hzm ⟨(hz.1.trans ht.1).le, ht.2.le⟩ ht.1)

private theorem crossing_unique {f : ℝ → ℝ} (hz : Crossing f z)
    (hx : x ∈ Ioo (0 : ℝ) (π/2)) (h : f x = 0) : x = z := by
  rcases lt_trichotomy x z with hlt | he | hgt
  · exact False.elim ((hz.2.2.1 x ⟨hx.1, hlt⟩).ne h)
  · exact he
  · exact False.elim ((hz.2.2.2 x ⟨hgt, hx.2⟩).ne' h)

private theorem crossing_min (hz : Crossing (H a) z) (hx : x ∈ Ioc (0 : ℝ) (π/2)) (hne : x ≠ z) :
    F a z < F a x := by
  have hc : ContinuousOn (F a) (Ioc 0 (π/2)) :=
    fun t ht => (F_deriv a ht).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with h|h
  · have hd : StrictAntiOn (F a) (Icc x z) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hc.mono fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans hz.1.2.le⟩)
      rw [interior_Icc]
      intro t ht
      have hh := hx.1.trans ht.1
      have hu := ht.2.trans hz.1.2
      rw [(F_deriv a ⟨hh, hu.le⟩).deriv]
      exact div_neg_of_neg_of_pos (hz.2.2.1 t ⟨hh, ht.2⟩)
        (pow_pos (sin_pos_of_pos_of_lt_pi hh (by linarith [pi_pos])) 3)
    exact hd (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  · have hi : StrictMonoOn (F a) (Icc z x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hc.mono fun t ht => ⟨hz.1.1.trans_le ht.1, ht.2.trans hx.2⟩)
      rw [interior_Icc]
      intro t ht
      have hh := hz.1.1.trans ht.1
      have hu := ht.2.trans_le hx.2
      rw [(F_deriv a ⟨hh, hu.le⟩).deriv]
      exact div_pos (hz.2.2.2 t ⟨ht.1, hu⟩)
        (pow_pos (sin_pos_of_pos_of_lt_pi hh (by linarith [pi_pos])) 3)
    exact hi (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

private theorem characterise (ha : a ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) (π/2)) :
    H a x = 0 ↔ tan x = 2 * G a x / cos (a*x) := by
  have hc := cos_pos ha ⟨hx.1, hx.2.le⟩
  have hx' := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [hx.1, pi_pos], hx.2⟩
  rw [H, sub_eq_zero, tan_eq_sin_div_cos, div_eq_div_iff hx'.ne' hc.ne', mul_comm (sin x)]

private theorem inv_mem (hL : 2 ≤ L) : (L : ℝ)⁻¹ ∈ Ico (0 : ℝ) 1 := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ h⟩

private theorem finite_stationary (hL : 2 ≤ L) (hx : x ∈ Ioo (0 : ℝ) (π/2)) :
    H (L : ℝ)⁻¹ x = 0 ↔ tan x = 2 * L * tan (x / L) := by
  have h : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [characterise (inv_mem hL) hx, G, if_neg (inv_pos.mpr h).ne', inv_mul_eq_div,
    div_inv_eq_mul, tan_eq_sin_div_cos (x / L)]
  ring_nf

private theorem at_zero (hx : x ∈ Ioo (0 : ℝ) (π/2)) :
    H 0 x = 0 ↔ tan x = 2 * x := by
  rw [characterise (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp) hx]
  simp [G]

private theorem finite_cross (hL : 2 ≤ L) (hz : z ∈ Ioo (0 : ℝ) (π/2))
    (he : tan z = 2 * L * tan (z / L)) : Crossing (H (L : ℝ)⁻¹) z := by
  obtain ⟨y, hy⟩ := crossing_exists (inv_mem hL)
  rwa [crossing_unique hy hz ((finite_stationary hL hz).mpr he)]

/-- Existence and uniqueness of the positive root on the first branch. -/
theorem finite_root (hL : 2 ≤ L) :
    ∃! z : ℝ, z ∈ Ioo (0 : ℝ) (π/2) ∧ tan z = 2 * L * tan (z / L) := by
  obtain ⟨z, hz⟩ := crossing_exists (inv_mem hL)
  refine ⟨z, ⟨hz.1, (finite_stationary hL hz.1).mp hz.2.1⟩, ?_⟩
  intro x hx
  exact crossing_unique hz hx.1 ((finite_stationary hL hx.1).mpr hx.2)

theorem limiting_root :
    ∃! z : ℝ, z ∈ Ioo (0 : ℝ) (π/2) ∧ tan z = 2 * z := by
  obtain ⟨z, hz⟩ := crossing_exists (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp)
  refine ⟨z, ⟨hz.1, (at_zero hz.1).mp hz.2.1⟩, ?_⟩
  intro x hx
  exact crossing_unique hz hx.1 ((at_zero hx.1).mpr hx.2)

private theorem F_finite (hL : 2 ≤ L) (x : ℝ) :
    F (L : ℝ)⁻¹ x = L * (sin (x/L) / sin x ^ 2) := by
  have hh : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [F, G, if_neg (inv_pos.mpr hh).ne', inv_mul_eq_div, div_inv_eq_mul]
  ring

private theorem F_zero (x : ℝ) : F 0 x = x / sin x ^ 2 := by simp [F, G]

private theorem field_angle (hL : 2 ≤ L) (hx : x ∈ Ioc (0 : ℝ) (π/2)) :
    x / L ∈ Ioo (0 : ℝ) (π/2) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hc := scaled_angle (inv_mem hL) hx
  rw [inv_mul_eq_div] at hc
  exact ⟨div_pos hx.1 hp, hc.2⟩

theorem trial_field (hL : 2 ≤ L) (hx : x ∈ Ioc (0 : ℝ) (π/2)) :
    sin (x / L) ∈ Ioc (0 : ℝ) 1 ∧ cost L (sin (x / L)) = sin (x / L) / sin x ^ 2 := by
  have ha := field_angle hL hx
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨⟨sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos]), sin_le_one _⟩, ?_⟩
  rw [cost, arcsin_sin (by linarith [ha.1, pi_pos]) ha.2.le, mul_div_cancel₀ _ hp.ne',
    min_eq_left hx.2]

/-- Every other field has strictly larger cost. This includes the upper branch. -/
theorem field_strict (hL : 2 ≤ L) (hz : z ∈ Ioo (0 : ℝ) (π/2))
    (he : tan z = 2 * L * tan (z / L)) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1)
    (hne : w ≠ sin (z / L)) : sin (z / L) / sin z ^ 2 < cost L w := by
  let t := min ((L : ℝ) * arcsin w) (π/2)
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hw' : 0 < arcsin w := arcsin_pos.mpr hw.1
  have ht : t ∈ Ioc (0 : ℝ) (π/2) :=
    ⟨lt_min (mul_pos hp hw') (by positivity), min_le_right _ _⟩
  have ht' : t ≠ z := by
    intro ht0
    have hu : (L : ℝ) * arcsin w < π/2 := by
      by_contra! h
      rw [show t = π/2 from min_eq_right h] at ht0
      exact hz.2.ne' ht0
    apply hne
    rw [← ht0, show t = (L : ℝ) * arcsin w from min_eq_left hu.le,
      mul_div_cancel_left₀ _ hp.ne', sin_arcsin (by linarith [hw.1]) hw.2]
  have hmin := crossing_min (finite_cross hL hz he) ht ht'
  rw [F_finite hL, F_finite hL] at hmin
  apply lt_of_lt_of_le ((mul_lt_mul_iff_right₀ hp).mp hmin)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have htlo := (field_angle hL ht).1
  have hle : t / L ≤ arcsin w :=
    (div_le_iff₀' hp).mpr (min_le_left _ _)
  exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (arcsin_le_pi_div_two w)
    hle).trans_eq (sin_arcsin (by linarith [hw.1]) hw.2)

/-- The infimum over fields is attained at sin(z/L). -/
theorem minimum_formula (hL : 2 ≤ L) (hz : z ∈ Ioo (0 : ℝ) (π/2))
    (he : tan z = 2 * L * tan (z / L)) : minimum L = sin (z / L) / sin z ^ 2 := by
  have hh := trial_field hL (show z ∈ Ioc (0 : ℝ) (π/2) from ⟨hz.1, hz.2.le⟩)
  apply IsLeast.csInf_eq
  refine ⟨⟨_, hh.1, hh.2⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  by_cases hn : w = sin (z/L)
  · rw [hn, hh.2]
  exact (field_strict hL hz he hw hn).le

/-- Multiplicative comparison with the limiting objective, uniform on the
first branch. Its lower factor is independent of the trial angle x. -/
private theorem uniform_comparison (hL : 2 ≤ L) (hx : x ∈ Ioc (0 : ℝ) (π/2)) :
    cos ((π/2) / L) * F 0 x ≤ F (L : ℝ)⁻¹ x ∧ F (L : ℝ)⁻¹ x ≤ F 0 x := by
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he := field_angle hL hx
  have he' := field_angle hL (show π/2 ∈ Ioc (0 : ℝ) (π/2) from ⟨by positivity, le_rfl⟩)
  have hlo : cos ((π / 2) / L) * x ≤ L * sin (x / L) := by
    have hc : 0 < cos (x / L) :=
      cos_pos_of_mem_Ioo ⟨by linarith [he.1, pi_pos], he.2⟩
    have ht := Real.lt_tan he.1 he.2
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc, div_mul_eq_mul_div, div_lt_iff₀ hp] at ht
    have hb := cos_le_cos_of_nonneg_of_le_pi he.1.le
      (show π/2 / L ≤ π by linarith [he'.2, pi_pos]) (div_le_div_of_nonneg_right hx.2 hp.le)
    linarith only [mul_le_mul_of_nonneg_right hb hx.1.le, ht]
  have hhi : L * sin (x / L) ≤ x :=
    (le_div_iff₀' hp).mp (Real.sin_le he.1.le)
  rw [F_zero, F_finite hL, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hlo (sq_nonneg _), div_le_div_of_nonneg_right hhi (sq_nonneg _)⟩

private theorem min_le {t : ℝ} (hz : Crossing (H a) z) (ht : t ∈ Ioc (0 : ℝ) (π/2)) :
    F a z ≤ F a t := by
  rcases eq_or_ne t z with h|h
  · rw [h]
  exact (crossing_min hz ht h).le

/-- Finite-size bounds which imply the scaled limit without any convergence
assumption on the optimizing angles. -/
theorem minimum_bounds (hL : 2 ≤ L) (hz : z ∈ Ioo (0 : ℝ) (π/2)) (he : tan z = 2 * z) :
    cos ((π/2) / L) * (z / sin z ^ 2) ≤ L * minimum L ∧ L * minimum L ≤ z / sin z ^ 2 := by
  obtain ⟨y, hy, _⟩ := finite_root hL
  have hy' := finite_cross hL hy.1 hy.2
  obtain ⟨u, hu⟩ := crossing_exists (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp)
  have hz' : Crossing (H 0) z := by
    rwa [crossing_unique hu hz ((at_zero hz).mpr he)]
  have hym : y ∈ Ioc (0 : ℝ) (π/2) := ⟨hy.1.1, hy.1.2.le⟩
  have hzm : z ∈ Ioc (0 : ℝ) (π/2) := ⟨hz.1, hz.2.le⟩
  have hc := cos_pos (inv_mem hL) (show π/2 ∈ Ioc (0 : ℝ) (π/2) from ⟨by positivity, le_rfl⟩)
  rw [inv_mul_eq_div] at hc
  rw [minimum_formula hL hy.1 hy.2, ← F_finite hL, ← F_zero]
  exact ⟨(mul_le_mul_of_nonneg_left (min_le hz' hym) hc.le).trans (uniform_comparison hL hym).1,
    (min_le hy' hzm).trans (uniform_comparison hL hzm).2⟩

theorem scaled_minimum_tendsto (hz : z ∈ Ioo (0 : ℝ) (π/2)) (he : tan z = 2 * z) :
    Tendsto (fun L : ℕ => (L : ℝ) * minimum L) atTop (𝓝 (z / sin z ^ 2)) := by
  have hh : Tendsto (fun L : ℕ => (π / 2) / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have hc : Tendsto (fun L : ℕ => cos ((π/2) / L)) atTop (𝓝 1) := by
    simpa only [cos_zero, Function.comp_def] using
      (Real.continuous_cos.continuousAt (x := 0)).tendsto.comp hh
  have hlo := hc.mul_const (z / sin z ^ 2)
  rw [one_mul] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · exact (eventually_ge_atTop (2 : ℕ)).mono fun _ h => (minimum_bounds h hz he).1
  · exact (eventually_ge_atTop (2 : ℕ)).mono fun _ h => (minimum_bounds h hz he).2

end FieldInterval.Optimum
