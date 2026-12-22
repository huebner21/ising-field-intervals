import Field.Sine

/-! Cubic dispersion and the pointwise step of the Fourier bubble estimate.
A rational polynomial certificate avoids differentiating the singular sine quotient. -/

namespace FieldInterval
noncomputable section

open Real

private theorem certificate {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 2.47) :
    1 ≤ (1+3/5*v)*(1-v/6+v^2/128)^2 := by
  let s := 2.47 - v
  have hs : 0 ≤ s := sub_nonneg.mpr hu
  have h : (1+3/5*v)*(1-v/6+v^2/128)^2 = 1 + v *
      (117856862087/73728000000000 + 3045400801/46080000000*s +
        5591931/409600000*s^2 + 1167/1024000*s^3 + 3/81920*s^4) := by
    unfold s
    ring
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

theorem one_coordinate (t : ℝ) (ht : |t| ≤ π) :
    t^2 ≤ (1+3/20*t^2)*(2*(1-cos t)) := by
  let u := |t|/2
  have hp : 0 ≤ u := by unfold u; positivity
  have hu : u ≤ π/2 := by unfold u; linarith
  have h : u^2 ≤ 2.47 := by nlinarith [Real.pi_lt_d4]
  have hs := sin_minorant hp hu
  have hn : 0 ≤ u*(1-u^2/6+(u^2)^2/128) :=
    mul_nonneg hp (by linarith only [h, sq_nonneg (u^2)])
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hs 2)
    (show 0 ≤ 1+3/5*u^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (certificate (sq_nonneg u) h) (sq_nonneg u)
  have h3 : u^2 ≤ (1+3/5*u^2)*(sin u)^2 := by linarith only [h1,h2]
  rw [Real.sin_sq_eq_half_sub, show 2*u = |t| by unfold u; ring, Real.cos_abs] at h3
  have h4 : u^2 = t^2/4 := by unfold u; rw [div_pow, sq_abs]; norm_num
  rw [h4] at h3
  linarith only [h3]

def dispersion {d : ℕ} (k : Fin d → ℝ) := ∑ i, 2 * (1 - cos (k i))
def radiusSq {d : ℕ} (k : Fin d → ℝ) := ∑ i, (k i)^2

theorem dispersion_control {d : ℕ} (k : Fin d → ℝ) (hk : ∀ i, |k i| ≤ π) :
    radiusSq k ≤ (1+3/20*radiusSq k) * dispersion k := by
  unfold dispersion
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs : (k i)^2 ≤ radiusSq k :=
    Finset.single_le_sum (f := fun j => (k j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  apply (one_coordinate _ (hk i)).trans
  exact mul_le_mul_of_nonneg_right (by linarith)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))

theorem inverse_dispersion {d : ℕ} (k : Fin d → ℝ) (hk : ∀ i, |k i| ≤ π)
    (hr : 0 < radiusSq k) :
    (dispersion k)⁻¹ ≤ (radiusSq k)⁻¹ + 3/20 := by
  have h := dispersion_control k hk
  have hd := pos_of_mul_pos_right (hr.trans_le h) (by positivity)
  field_simp
  linarith only [h]

theorem bubble_pointwise {d : ℕ} (k : Fin d → ℝ) (hk : ∀ i, |k i| ≤ π)
    (hr : 0 < radiusSq k) {F t x : ℝ} (ht : 0 < t) (hf : 0 ≤ F) (hx : F ≤ x)
    (hir : F ≤ (t*dispersion k)⁻¹) :
    F^2 ≤ min x (t*radiusSq k)⁻¹ ^ 2 + 3/(10*t)*F := by
  rw [mul_inv] at hir
  have h := mul_le_mul_of_nonneg_left (inverse_dispersion k hk hr) (inv_nonneg.mpr ht.le)
  let c := 3/(20*t)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : 3/(10*t) = 2*c := by unfold c; ring
  rw [he]
  by_cases hsmall : F ≤ c
  · nlinarith only [sq_nonneg (min x (t*radiusSq k)⁻¹),
      mul_le_mul_of_nonneg_right hsmall hf, mul_nonneg hc hf]
  have hu : F - c ≤ min x (t*radiusSq k)⁻¹ := by
    apply le_min (by linarith)
    rw [mul_inv]
    unfold c
    rw [div_mul_eq_div_div, div_eq_mul_inv (3/20)]
    linarith only [hir,h]
  nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hsmall)) hu 2, sq_nonneg c]

end
end FieldInterval
