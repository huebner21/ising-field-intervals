import Field.Lower
import Field.Minimax
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Theorem 3 for arbitrary Borel probability laws. The support condition
is stated almost everywhere on [0,1), excluding an atom at the pole. This
is essential because Lean defines the reciprocal of zero to be zero. -/
noncomputable section
namespace FieldInterval
open Polynomial MeasureTheory Filter Set
variable {L : ℕ} {w c : ℝ} {μ : Measure ℝ} {P : ℝ[X]}

def MomentData (L : ℕ) (μ : Measure ℝ) : Fin L → ℝ :=
  fun i => ∫ x, x^i.val ∂μ

def statistic (L : ℕ) (P : ℝ[X]) (m : Fin L → ℝ) := ∑ i, P.coeff i.val * m i

def Rule (L : ℕ) (w c : ℝ) (S : (Fin L → ℝ) → ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    (∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) 1) → Integrable (fun x : ℝ => (1-x)⁻¹) μ →
      (∫ x, R w x ∂μ) ≤ S (MomentData L μ) ∧
        S (MomentData L μ) ≤ c * ∫ x, (1-x)⁻¹ ∂μ

theorem atom_test {S : (Fin L → ℝ) → ℝ} (h : Rule L w c S) : OnAtoms L w c S := by
  intro x a hu ha hs
  let m := fun i => ENNReal.ofReal (a i) • Measure.dirac (x i)
  let ν := ∑ i, m i
  have hm (f : ℝ → ℝ) (i) : Integrable f (m i) :=
    (integrable_dirac (by simp : ‖f (x i)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
  have hi (f : ℝ → ℝ) : ∫ t, f t ∂ν = ∑ i, a i * f (x i) := by
    rw [show ν = ∑ i, m i from rfl, integral_finset_sum_measure (fun i _ => hm f i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [show m i = ENNReal.ofReal (a i) • Measure.dirac (x i) from rfl,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha i), smul_eq_mul]
  have hp : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.finset_sum_apply]
    simp only [m,Measure.smul_apply,measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i),hs,ENNReal.ofReal_one]
  have hn : ∀ᵐ t ∂ν, t ∈ Ico (0:ℝ) 1 := by
    rw [ae_iff]
    unfold ν
    rw [Measure.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [m, Measure.smul_apply, (hu i).1, (hu i).2]
  have hj : Integrable (fun t : ℝ => (1-t)⁻¹) ν :=
    integrable_finset_sum_measure.mpr (fun i _ => hm _ i)
  have he : MomentData L ν = moments x a := by
    funext j
    exact hi (fun t => t^j.val)
  have hh := h ν hp hn hj
  rw [he,hi,hi] at hh
  exact hh

theorem power_integrable [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (n : ℕ) : Integrable (fun x => x^n) μ := by
  apply Integrable.of_bound ((continuous_id.pow n).aestronglyMeasurable) 1
  filter_upwards [hs] with x hx
  change ‖x^n‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 n)]
  exact pow_le_one₀ hx.1 hx.2

theorem expand (hd : P.natDegree < L) (x : ℝ) :
    P.eval x = ∑ i : Fin L, P.coeff i.val * x^i.val := by
  rw [eval_eq_sum_range' hd]
  exact (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * x^j) L).symm

theorem polynomial_integrable [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hd : P.natDegree < L) : Integrable (fun x => P.eval x) μ := by
  simp_rw [expand hd]
  exact integrable_finset_sum _ (fun i _ => (power_integrable hs i.val).const_mul _)

theorem statistic_eq [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hd : P.natDegree < L) :
    statistic L P (MomentData L μ) = ∫ x, P.eval x ∂μ := by
  simp_rw [expand hd]
  rw [integral_finset_sum _ (fun i _ => (power_integrable hs i.val).const_mul _)]
  simp only [statistic, MomentData, integral_const_mul]

theorem lower_comparison [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (hp : CostBound L w c P) (hw : 0 < w) (hu : w ≤ 1) :
    (∫ x, R w x ∂μ) ≤ statistic L P (MomentData L μ) := by
  rw [statistic_eq hs hp.1]
  have hp' := polynomial_integrable hs hp.1
  have hi : Integrable (R w) μ := by
    apply hp'.mono' (by unfold R; exact (by fun_prop : Measurable (fun x : ℝ =>
      w / (1 - (1 - w^2)*x))).aestronglyMeasurable)
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R w x from
      div_nonneg hw.le (denom_pos hw hu hx.2).le)]
    exact (hp.2 x hx).1
  apply integral_mono_ae hi hp'
  filter_upwards [hs] with x hx using (hp.2 x hx).1

theorem upper_comparison [IsFiniteMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Ico (0:ℝ) 1)
    (hp : CostBound L w c P) (hj : Integrable (fun x : ℝ => (1-x)⁻¹) μ) :
    statistic L P (MomentData L μ) ≤ c * ∫ x, (1-x)⁻¹ ∂μ := by
  have hs' : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := hs.mono (fun _ hx => Ico_subset_Icc_self hx)
  rw [statistic_eq hs' hp.1, ← integral_const_mul]
  apply integral_mono_ae (polynomial_integrable hs' hp.1) (hj.const_mul _)
  filter_upwards [hs] with x hx
  rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr hx.2), mul_comm]
  exact (hp.2 x (Ico_subset_Icc_self hx)).2

theorem nonlinear_minimax (hL : 2 ≤ L) (hw : 0 < w) (hu : w ≤ 1) :
    (∃ S, Rule L w c S) ↔ fullCost L w ≤ c := by
  constructor
  · rintro ⟨S,h⟩
    have hh := atom_test h
    rcases lt_or_ge w (threshold L) with hl | hl
    · rw [small_cost hL hw hl.le]
      exact onAtoms_small hL hw (hl.trans (threshold_data hL).2.1) (small_angle hL hw hl) hh
    · rw [large_cost hL hl]
      exact onAtoms_zero hh
  · intro hc
    obtain ⟨p,hp⟩ := (minimax hL hw hu).1
    have hb : CostBound L w c p :=
      ⟨hp.1, fun x hx => ⟨(hp.2 x hx).1, (hp.2 x hx).2.trans hc⟩⟩
    refine ⟨statistic L p, ?_⟩
    intro ν hν hs hj
    exact ⟨lower_comparison (hs.mono fun _ hx => Ico_subset_Icc_self hx) hb hw hu,
      upper_comparison hs hb hj⟩

end FieldInterval
