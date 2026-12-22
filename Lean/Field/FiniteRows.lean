import Field.Coefficient
import Field.BallCertificate
import Field.HigherIntegral

/-! # The finite data theorem
This version neither assumes stabilization on tori nor asks for the rows
after order L−1. It identifies exactly the supplied coefficients by their
successive Taylor limits. The positive-field thermodynamic limit and
the statistical-mechanics estimates are explicit hypotheses.
-/
namespace FieldInterval
noncomputable section
open Real MeasureTheory Set Filter Topology Polynomial Walk

def input {L : ℕ} (T : Table L) (y : ℚ) (j : ℕ) : ℝ :=
  if hj : j < L then (horner y (T ⟨j,hj⟩) : ℝ) else 0

/-- Only the L Taylor coefficients supplied by the caller are specified. -/
structure Observation {L : ℕ} (d : ℕ) (T : Table L) (M χ : ℝ → ℝ)
    (y : ℚ) (m : ℝ → ℝ) (p : ℕ → LeeYang.Roots) : Prop where
  circle : ∀ n, Torus.Factorization d n (K y) (p n)
  limit : ∀ h : ℝ, 0 < h →
    Tendsto (fun n => Torus.mag d n (K y) h) atTop (𝓝 (m (tanh h)))
  data : ∀ j < L, Tendsto (remainder m (input T y) j) (𝓝[<] 1) (𝓝 (input T y j))
  right : Tendsto (fun h => m (tanh h)) (𝓝[>] 0) (𝓝 (M (K y)))
  monotone : MonotoneOn (fun h => m (tanh h)) (Ioi 0)
  ghs : K y < critical M → ∀ h : ℝ, 0 < h → m (tanh h) ≤ h*χ (K y)

def Observed {L : ℕ} (d : ℕ) (T : Table L) (M χ : ℝ → ℝ) (lo hi : ℚ) :=
  ∀ y ∈ Icc lo hi, ∃ m p, Observation d T M χ y m p

variable {L d : ℕ} {T : Table L} {M χ : ℝ → ℝ} {y : ℚ}
    {m : ℝ → ℝ} {p : ℕ → LeeYang.Roots} {lo hi : ℚ}

theorem Observation.law (A : Observation d T M χ y m p) :
    ∃ (a : ℕ → ℝ) (μ : Measure ℝ), LeeYang.Law m a μ ∧
      ∀ j < L, input T y j = a j := by
  obtain ⟨ν,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n => (p n).empirical)
  let a := fun j : ℕ => ∫ x, x^j ∂(LeeYang.push ν)
  have hl : LeeYang.Law m a (LeeYang.push ν) := by
    refine ⟨LeeYang.push_prob ν,LeeYang.push_support ν,?_,fun _ => rfl⟩
    intro u hu
    have hc : Continuous (fun x : LeeYang.Segment => R u x) := by
      unfold R
      exact continuous_const.div (continuous_const.sub (continuous_const.mul
        continuous_subtype_val)) (fun x => (denom_pos hu.1 hu.2.le x.property.2).ne')
    have hm : Measurable (R u) := by unfold R; fun_prop
    have he := LeeYang.limit_integral ht (R u) hm hc
    simp only [Function.comp_def, LeeYang.Roots.integral_field _ hu.1] at he
    have hlim : Tendsto (fun n => (p n).mag u) atTop (𝓝 (m u)) := by
      obtain ⟨h,hh,rfl⟩ := positive_field hu
      have hh' := A.limit h hh
      simp_rw [fun n => Torus.mag_eq (A.circle n) hh] at hh'
      exact hh'
    exact tendsto_nhds_unique (hlim.comp hφ.tendsto_atTop) he
  exact ⟨a,_,hl,hl.first_rows A.data⟩

theorem Observation.stat (A : Observation d T M χ y m p) (hL : 2 ≤ L) :
    M (K y) ≤ (evaluate T y : ℝ) ∧
    (K y < critical M → (evaluate T y : ℝ) ≤ fullCost L (trialW L)*χ (K y) ∧ 0 ≤ χ (K y)) := by
  obtain ⟨a,μ,hl,ha⟩ := A.law
  letI := hl.prob
  have hp := trialPoly_spec hL
  have hw := trial_mem hL
  have he : (evaluate T y : ℝ) =
      statistic L ((trialPoly L).map (algebraMap ℚ ℝ)) (MomentData L μ) := by
    simp only [evaluate,statistic,MomentData,Rat.cast_sum,Rat.cast_mul,coeff_map]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hl.moments,← ha i.val i.isLt,← rowCoeff_eq hL i.isLt]
    simp [input,i.isLt,rowCoeff]
  rw [he]
  constructor
  · refine le_trans ?_ (lower_comparison hl.support hp hw.1 hw.2.le)
    rw [← hl.field _ hw]
    obtain ⟨h,hh,heq⟩ := positive_field hw
    rw [← heq]
    apply le_of_tendsto A.right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with t ht ht'
    exact A.monotone ht hh (le_of_lt ht')
  · intro hc
    obtain ⟨hs,hj,hx⟩ := hl.susceptibility (A.ghs hc)
    have hpos : 0 ≤ fullCost L (trialW L) := hw.1.le.trans (cost_at_zero hp)
    refine ⟨(upper_comparison hs hp hj).trans (mul_le_mul_of_nonneg_left hx hpos), ?_⟩
    refine le_trans (integral_nonneg_of_ae ?_) hx
    filter_upwards [hs] with x hx'
    exact inv_nonneg.mpr (sub_nonneg.mpr hx'.2.le)

theorem cubic_eq {L : ℕ} (T : Table L) : cubic T = rationalInterval L (evaluate T) := by
  unfold cubic
  split
  · rename_i h
    simp [rationalInterval,h]
  · rfl

/-- Main cubic statement. The same rational function of the finite table
works for every model satisfying the indicated hypotheses. -/
theorem finite_cubic {μ : Measure Momentum} [IsProbabilityMeasure μ] (hL : 2 ≤ L)
    (A : Observed 3 T M χ (4/11) (4/9)) (hd : Ordered (critical M) M) (hpath : PathComparison M)
    (hf : SpectrumInput μ (critical M) χ) (hw : WaveInput μ) :
    let I := cubic T
    critical M ∈ Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  rw [cubic_eq]
  have hs := starting_interval (critical_nonneg M) hpath hd (hf.reduce hw) hw.integrable hw.series
    hw.toWalkInput.gaussian_comparison
  refine rational_from_fourier hL hs (fun t _ => hd t) ?_ (hf.reduce hw) ?_
  · intro y hy _
    obtain ⟨_,_,a⟩ := A y hy
    exact (a.stat hL).1
  · intro y hy hc
    obtain ⟨_,_,a⟩ := A y hy
    exact ((a.stat hL).2 hc).1

open Higher in
theorem finite_higher {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] (hL : 2 ≤ L)
    (hd : 4 ≤ d) (A : Observed d T M χ (1/3) (y₀ d))
    (hs : critical M ∈ Icc (K (y₀ d)) (K (1/3))) (ho : Ordered (critical M) M)
    (hCube : CubeInput μ) (hf : Higher.SubcriticalInput μ (critical M) χ) :
    let I := higher d T
    critical M ∈ Icc I.1 I.2 ∧ I.2 - I.1 ≤ (4+6*Higher.constant d)*(weight d L / L) ^ (2/3:ℝ) := by
  refine higher_from_fourier (M := M) (U := evaluate T) hd (by omega) hs ?_ hCube hf ?_
  · intro y hy hc
    obtain ⟨_,_,a⟩ := A y hy
    exact ⟨(ho _ hc).1,(ho _ hc).2,(a.stat hL).1⟩
  · intro y hy hc
    obtain ⟨_,_,a⟩ := A y hy
    obtain ⟨hb,hpos⟩ := (a.stat hL).2 hc
    exact hb.trans (mul_le_mul_of_nonneg_right
      (sine_cost (show (2:ℝ) ≤ L by exact_mod_cast hL)).le hpos)

end
end FieldInterval
