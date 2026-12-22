import Field.Moments
import Field.LeeYang
import Field.Sine
import Field.Bisect

/-! # From only L moment rows to two one-sided estimates

Rows are indexed from zero. The polynomial is chosen before the model or the
temperature is specified. The proof uses the endpoint integral only on the
subcritical side, so it is valid in the presence of a spontaneous term.
-/
noncomputable section
namespace FieldInterval
open Polynomial Real MeasureTheory Set

def trialW (L : ℕ) : ℝ := 7/(6*L)

theorem trial_mem {L : ℕ} (hL : 2 ≤ L) : trialW L ∈ Ioo (0:ℝ) 1 := by
  have hn : (2:ℝ) ≤ L := by exact_mod_cast hL
  have h : 0 < (L:ℝ) := by linarith
  unfold trialW
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

def Trial (L : ℕ) (p : ℚ[X]) :=
  CostBound L (trialW L) (fullCost L (trialW L)) (p.map (algebraMap ℚ ℝ))

theorem trial_exists {L : ℕ} (hL : 2 ≤ L) : ∃ p, Trial L p := by
  obtain ⟨hw,hu⟩ := trial_mem hL
  have ha : L * arcsin (trialW L) < π/2 :=
    (angle_bounds (by exact_mod_cast hL : (2:ℝ) ≤ L)).2
  obtain ⟨p,hp⟩ := Kernel.rational hL hw hu ha.le
    ⟨7/(6*L), by push_cast; rfl⟩
  refine ⟨p, ?_⟩
  unfold Trial fullCost
  rw [hp, min_eq_left ha.le]
  exact Kernel.feasible hL hw hu ha.le

def rowValue (rows : ℕ → ℚ[X]) (y : ℚ) (j : ℕ) : ℝ := ((rows j).eval y : ℚ)

def rationalStatistic (L : ℕ) (p : ℚ[X]) (rows : ℕ → ℚ[X]) (y : ℚ) : ℚ :=
  ∑ i : Fin L, p.coeff i.val * (rows i.val).eval y

theorem finite_data {L : ℕ} (p : ℚ[X]) {r s : ℕ → ℚ[X]}
    (h : ∀ i < L, r i = s i) : rationalStatistic L p r = rationalStatistic L p s := by
  funext y
  unfold rationalStatistic
  exact Finset.sum_congr rfl fun i _ => by rw [h i.val i.isLt]

theorem statistic_cast {L : ℕ} (p : ℚ[X]) {rows : ℕ → ℚ[X]} {y : ℚ}
    {m : ℝ → ℝ} {μ : Measure ℝ} (hl : LeeYang.Law m (rowValue rows y) μ) :
    (rationalStatistic L p rows y : ℝ) =
      statistic L (p.map (algebraMap ℚ ℝ)) (MomentData L μ) := by
  simp only [rationalStatistic, statistic, MomentData, Rat.cast_sum, Rat.cast_mul, coeff_map]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hl.moments]
  simp [rowValue]

/-- The order comparison is needed only above c, and GHS only below c.
No information at the as yet unknown critical temperature is required. -/
def PhysicalRows (rows : ℕ → ℚ[X]) (c : ℝ) (M χ : ℝ → ℝ) (lo hi : ℚ) : Prop :=
  ∀ y ∈ Icc lo hi, ∃ (m : ℝ → ℝ) (μ : Measure ℝ),
    LeeYang.Law m (rowValue rows y) μ ∧
    (c < K y → ∀ u ∈ Ioo (0:ℝ) 1, M (K y) ≤ m u) ∧
    (K y < c → ∀ h : ℝ, 0 < h → m (Real.tanh h) ≤ h*χ (K y))

variable {L : ℕ} {p : ℚ[X]} {rows : ℕ → ℚ[X]} {c : ℝ} {M χ : ℝ → ℝ}
  {lo hi : ℚ}

theorem Trial.ordered (hp : Trial L p) (hL : 2 ≤ L)
    (H : PhysicalRows rows c M χ lo hi) (y : ℚ) (hy : y ∈ Icc lo hi) (hc : c < K y) :
    M (K y) ≤ (rationalStatistic L p rows y : ℝ) := by
  obtain ⟨m,μ,hl,hm,_⟩ := H y hy
  letI := hl.prob
  have ht := trial_mem hL
  rw [statistic_cast p hl]
  refine (hm hc _ ht).trans ?_
  rw [hl.field _ ht]
  exact lower_comparison hl.support hp ht.1 ht.2.le

theorem Trial.subcritical (hp : Trial L p) (hL : 2 ≤ L)
    (H : PhysicalRows rows c M χ lo hi) (y : ℚ) (hy : y ∈ Icc lo hi) (hc : K y < c) :
    (rationalStatistic L p rows y : ℝ) ≤ fullCost L (trialW L)*χ (K y) ∧ 0 ≤ χ (K y) := by
  obtain ⟨m,μ,hl,_,hg⟩ := H y hy
  letI := hl.prob
  obtain ⟨hs,hj,hx⟩ := hl.susceptibility (hg hc)
  have hc' : 0 ≤ fullCost L (trialW L) := (trial_mem hL).1.le.trans (cost_at_zero hp)
  rw [statistic_cast p hl]
  refine ⟨(upper_comparison hs hp hj).trans (mul_le_mul_of_nonneg_left hx hc'), ?_⟩
  refine le_trans (integral_nonneg_of_ae ?_) hx
  filter_upwards [hs] with x hx'
  exact inv_nonneg.mpr (sub_nonneg.mpr hx'.2.le)

end FieldInterval
