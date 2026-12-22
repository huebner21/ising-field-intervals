import Field.WalkMomentsCertificate

/-! # The two exceptional endpoints of the simple walk symbol -/
namespace FieldInterval.Walk
noncomputable section
open Real MeasureTheory Set

theorem cube_domain : ∀ᵐ k ∂cubeLaw, ∀ i, |k i| ≤ π := by
  have hm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  filter_upwards [ae_restrict_mem (μ := normalizedVolume) hm] with k hk
  exact fun i => abs_le.mpr (hk i (mem_univ i))

theorem cube_off (x : ℝ) : ∀ᵐ k ∂cubeLaw, k 0 ≠ x := by
  apply ae_restrict_of_ae
  apply Measure.ae_smul_measure
  exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 0 x

theorem cube_support : ∀ᵐ k ∂cubeLaw, |wave k| < 1 := by
  filter_upwards [cube_domain, cube_off 0, cube_off π, cube_off (-π)] with k hk h0 hp hn
  have hh := abs_le.mp (hk 0)
  have hc : -1 < cos (k 0) := by
    have hu := Real.cos_pos_of_mem_Ioo (x := k 0/2)
      ⟨by linarith [lt_of_le_of_ne hh.1 (Ne.symm hn)], by linarith [lt_of_le_of_ne hh.2 hp]⟩
    have hx : cos (k 0) = 2 * cos (k 0/2)^2 - 1 := by
      simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.cos_two_mul (k 0/2)
    nlinarith [sq_pos_of_pos hu]
  have hc' : cos (k 0) < 1 := by
    by_contra! h
    have he := le_antisymm (cos_le_one _) h
    have h1 := one_coordinate _ (hk 0)
    rw [he] at h1
    nlinarith [sq_pos_of_ne_zero h0]
  have hw : wave k = (cos (k 0) + cos (k 1) + cos (k 2))/3 := by
    simp [wave,dispersion,Fin.sum_univ_succ]
    ring
  rw [hw, abs_lt]
  constructor <;> linarith [cos_le_one (k 1), cos_le_one (k 2),
    neg_one_le_cos (k 1), neg_one_le_cos (k 2)]

theorem of_reflection
    (hr : ∀ f : ℝ → ℝ, Continuous f → (∫ k, f (wave k) ∂cubeLaw) = ∫ k, f (-wave k) ∂cubeLaw) :
    WaveInput cubeLaw :=
  ⟨cube_domain,cube_support,Measure.restrict_le_self,hr,cube_even⟩

end
end FieldInterval.Walk
