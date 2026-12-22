import Field.Higher

/-! Higher-dimensional AF integration, allowing the logarithmic bubble estimate at d=4. -/

namespace FieldInterval.Higher
noncomputable section

open Real

def A (d : ℕ) : ℝ := (2*d-1 : ℝ)/4

def base (d : ℕ) : ℝ :=
  1/(2*d) + (A d)^2 * (if d = 4 then 1 else (d:ℝ)/(d-4))

def slope (d : ℕ) : ℝ := if d = 4 then 2*(A d)^2 else 0

def constant (d : ℕ) := base d + slope d

theorem base_nonneg {d : ℕ} (hd : 4 ≤ d) : 0 ≤ base d := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ (d:ℝ)-4 := sub_nonneg.mpr hp
  unfold base
  split <;> positivity

theorem slope_nonneg (d : ℕ) : 0 ≤ slope d := by unfold slope; split <;> positivity

theorem constant_nonneg {d : ℕ} (hd : 4 ≤ d) : 0 ≤ constant d :=
  add_nonneg (base_nonneg hd) (slope_nonneg d)

def bubble (d : ℕ) (x : ℝ) : ℝ :=
  (A d)^2 * (if d = 4 then 1+2*log x else (d:ℝ)/(d-4))

theorem bubble_affine (d : ℕ) (x : ℝ) :
    1/(2*d) + bubble d x = base d + slope d * log x := by
  unfold bubble base slope
  split <;> ring

/-- Subcritical derivative and Fourier bubble inputs for d ≥ 4. -/
structure Estimates (d : ℕ) (c : ℝ) (X : ℝ → ℝ) : Prop where
  upper : c ≤ 1/2
  positive : ∀ t, K (y₀ d) ≤ t → t < c → 1 ≤ X t
  estimates : ∀ t, K (y₀ d) ≤ t → t < c →
    ∃ B v : ℝ, 0 ≤ B ∧ HasDerivAt X v t ∧
      2*d*X t ^ 2 ≤ (1+4*d*t*B)*v ∧ B ≤ bubble d (X t)

theorem K_nonneg {d : ℕ} (hd : 4 ≤ d) : 0 ≤ K (y₀ d) := by
  obtain ⟨hl,hu⟩ := y₀_range hd
  have hp : (0 : ℝ) < y₀ d := by exact_mod_cast (show 0 < y₀ d by linarith)
  have he := Real.log_le_log hp (show (y₀ d : ℝ) ≤ 1 by exact_mod_cast hu)
  rw [Real.log_one] at he
  unfold K
  linarith

theorem AF_deriv {d : ℕ} (hd : 4 ≤ d) {x B v t : ℝ}
    (hx : 1 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hb : 0 ≤ B)
    (haf : 2*d*x^2 ≤ (1+4*d*t*B)*v) (hb' : B ≤ bubble d x) :
    x^2 ≤ (base d + slope d * log x) * v := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hxp : 0 < x := by linarith
  have hv : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) haf) (by positivity)
  have hm := mul_le_mul_of_nonneg_right ht' hb
  have hu : 1+4*d*t*B ≤ 2*d*(1/(2*d) + bubble d x) := by
    rw [mul_add, mul_one_div_cancel (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm hp.le, mul_le_mul_of_nonneg_left hb' hp.le]
  rw [← bubble_affine]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*d by positivity)
  linarith only [haf, mul_le_mul_of_nonneg_right hu hv.le]

def potential (d : ℕ) (X : ℝ → ℝ) (t : ℝ) :=
  t + (constant d + slope d * log (X t)) / X t

theorem Estimates.deriv_nonpos {d : ℕ} (hd : 4 ≤ d) {c : ℝ} {X : ℝ → ℝ}
    (H : Estimates d c X) {t : ℝ} (ht : K (y₀ d) ≤ t) (ht' : t < c) :
    ∃ v, HasDerivAt (potential d X) v t ∧ v ≤ 0 := by
  obtain ⟨B,v,hb,hv,haf,hb'⟩ := H.estimates t ht ht'
  have hx := H.positive t ht ht'
  have hx' : 0 < X t := by linarith
  have ho := AF_deriv hd hx ((K_nonneg hd).trans ht) (ht'.le.trans H.upper) hb haf hb'
  have d1 := ((hv.log hx'.ne').const_mul (slope d)).const_add (constant d)
  refine ⟨_, (hasDerivAt_id' t).add (d1.div hv hx'.ne'), ?_⟩
  unfold constant
  field_simp
  linarith only [ho]

theorem Estimates.distance {d : ℕ} (hd : 4 ≤ d) {c : ℝ} {X : ℝ → ℝ}
    (H : Estimates d c X) {t : ℝ} (ht : K (y₀ d) ≤ t) (ht' : t < c) :
    c-t ≤ constant d * weight d (X t) / X t := by
  have D : ∀ s ∈ Set.Ico (K (y₀ d)) c, DifferentiableAt ℝ (potential d X) s ∧
      deriv (potential d X) s ≤ 0 := by
    intro s h
    obtain ⟨v,hv,hv'⟩ := H.deriv_nonpos hd h.1 h.2
    exact ⟨hv.differentiableAt, hv.deriv.trans_le hv'⟩
  have anti : AntitoneOn (potential d X) (Set.Ico (K (y₀ d)) c) :=
    antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun s hs => (D s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (D s (interior_subset hs)).1.differentiableWithinAt)
      (fun s hs => (D s (interior_subset hs)).2)
  have above : ∀ s ∈ Set.Ico (K (y₀ d)) c, s ≤ potential d X s := by
    intro s hs
    have hx := H.positive s hs.1 hs.2
    have hp : 0 < X s := by linarith
    have hg := Real.log_nonneg hx
    have hC := constant_nonneg hd
    have hS := slope_nonneg d
    exact le_add_of_nonneg_right (by positivity)
  have hs : c ≤ potential d X t := by
    by_contra! h
    obtain ⟨s,h1,h2⟩ := exists_between h
    have hts := (above t ⟨ht,ht'⟩).trans_lt h1
    have hm : s ∈ Set.Ico (K (y₀ d)) c := ⟨ht.trans hts.le,h2⟩
    exact h1.not_ge ((above s hm).trans (anti ⟨ht,ht'⟩ hm hts.le))
  have hx := H.positive t ht ht'
  have hnum : constant d + slope d * log (X t) ≤ constant d * weight d (X t) := by
    unfold weight
    split
    · unfold constant
      linarith only [mul_nonneg (base_nonneg hd) (Real.log_nonneg hx)]
    · rename_i h
      simp only [slope, if_neg h, zero_mul, add_zero, mul_one, le_refl]
  unfold potential at hs
  linarith only [hs, div_le_div_of_nonneg_right hnum (show 0 ≤ X t by linarith)]

/-- The higher-dimensional interval follows from the starting bracket,
ordered lower inequality, two moment comparisons, and AF/bubble estimates. -/
theorem higher_from_estimates {d L : ℕ} (hd : 4 ≤ d) (hL : 0 < L)
    {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (hstart : c ∈ Set.Icc (K (y₀ d)) (K (1/3)))
    (hordered : ∀ y ∈ Set.Icc (1/3) (y₀ d), c < K y →
      0 ≤ M (K y) ∧ 1 - (c/K y)^2 ≤ M (K y)^2 ∧ M (K y) ≤ (U y : ℝ))
    (hAF : Estimates d c X)
    (hsub : ∀ y ∈ Set.Icc (1/3) (y₀ d), K y < c →
      (U y : ℝ) ≤ (1.3801/L)*X (K y)) :
    let I := interval d L (constant d) U
    c ∈ Set.Icc I.1 I.2 ∧
      I.2 - I.1 ≤ (4+6*constant d)*(weight d L / L) ^ (2/3:ℝ) := by
  apply higher_interval (M := M) (X := X) hd hL
  refine ⟨hstart, (K_nonneg hd).trans hstart.1, constant_nonneg hd, hordered, ?_⟩
  intro y hy hc
  have hp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by linarith [hy.1])
  have hl : K (y₀ d) ≤ K y := by
    have hlog := Real.log_le_log hp (show (y:ℝ) ≤ y₀ d by exact_mod_cast hy.2)
    unfold K
    linarith
  exact ⟨zero_lt_one.trans_le (hAF.positive _ hl hc), hAF.distance hd hl hc, hsub y hy hc⟩

end
end FieldInterval.Higher
