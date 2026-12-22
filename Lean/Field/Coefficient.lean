import Field.Algorithm

/-! # Characterizing individual Taylor coefficients without stabilization

The n-th coefficient is the limit after subtracting the first n terms
and dividing by the n-th power of the high-field variable. Only that
coefficient and the preceding terms are used. -/
noncomputable section
namespace FieldInterval
open Polynomial Real MeasureTheory Filter Set Topology Finset

def remainder (m : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (u : ℝ) :=
  (m u/u - ∑ i ∈ range n, a i * (1-u^2)^i) / (1-u^2)^n

namespace LeeYang
variable {m : ℝ → ℝ} {a : ℕ → ℝ} {μ : Measure ℝ}

theorem Law.coefficient_mem (H : Law m a μ) (j : ℕ) : a j ∈ Icc (0:ℝ) 1 := by
  letI := H.prob
  rw [H.moments]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [H.support] with x hx
    exact pow_nonneg hx.1 j
  · have hh : ∀ᵐ x ∂μ, x^j ≤ (1:ℝ) :=
      H.support.mono (fun _ hx => pow_le_one₀ hx.1 hx.2)
    simpa using integral_mono_ae (power_integrable H.support j) (integrable_const _) hh

theorem Law.remainder_series (H : Law m a μ) (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasSum (fun i => a (i+n)*(1-u^2)^i) (remainder m a n u) := by
  have hp : 0 < 1-u^2 := by nlinarith [hu.1,hu.2]
  have hs := ((hasSum_nat_add_iff' n).mpr (H.series hu)).div_const ((1-u^2)^n)
  refine hs.congr_fun fun i => ?_
  rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_pos hp n).ne']

theorem Law.coef_bounds (H : Law m a μ) (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    a n ≤ remainder m a n u ∧ remainder m a n u ≤ a n + (1-u^2)*(u^2)⁻¹ := by
  have hp : 0 < 1-u^2 := by nlinarith [hu.1,hu.2]
  have ht : 1-u^2 < 1 := by nlinarith [hu.1]
  have h := (hasSum_nat_add_iff' 1).mpr (H.remainder_series n hu)
  simp only [sum_range_one, zero_add,pow_zero,mul_one] at h
  have hg := (hasSum_geometric_of_lt_one hp.le ht).mul_left (1-u^2)
  rw [sub_sub_cancel] at hg
  have hh : 0 ≤ remainder m a n u - a n :=
    h.nonneg fun i => mul_nonneg (H.coefficient_mem _).1 (pow_nonneg hp.le _)
  have he := (hg.sub h).nonneg (fun i => by
    change 0 ≤ (1-u^2)*(1-u^2)^i - a (i+1+n)*(1-u^2)^(i+1)
    rw [sub_nonneg, ← pow_succ' (1-u^2) i]
    exact mul_le_of_le_one_left (pow_nonneg hp.le (i+1)) (H.coefficient_mem _).2)
  exact ⟨sub_nonneg.mp hh, by linarith⟩

theorem Law.coefficient (H : Law m a μ) (n : ℕ) :
    Tendsto (remainder m a n) (𝓝[<] 1) (𝓝 (a n)) := by
  have h : ∀ᶠ u in 𝓝[<] (1:ℝ), u ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with u hu hu'
    exact ⟨hu',hu⟩
  have hl : Tendsto (fun u : ℝ => a n + (1-u^2)*(u^2)⁻¹) (𝓝[<] 1) (𝓝 (a n)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : ContinuousAt (fun u : ℝ => a n + (1-u^2)*(u^2)⁻¹) 1 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (h.mono fun _ hu => (H.coef_bounds n hu).1) (h.mono fun _ hu => (H.coef_bounds n hu).2)

theorem Law.first_rows (H : Law m a μ) {r : ℕ → ℝ} {L : ℕ}
    (ht : ∀ j < L, Tendsto (remainder m r j) (𝓝[<] 1) (𝓝 (r j))) :
    ∀ j < L, r j = a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he : remainder m r j = remainder m a j := by
      funext u
      have hh : (∑ i ∈ range j, r i * (1-u^2)^i) = ∑ i ∈ range j, a i * (1-u^2)^i :=
        sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi) (lt_trans (mem_range.mp hi) hj)]
      rw [remainder,remainder,hh]
    have h := ht j hj
    rw [he] at h
    exact tendsto_nhds_unique h (H.coefficient j)

end LeeYang
end FieldInterval
