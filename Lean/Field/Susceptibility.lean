import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The subcritical distance estimate from the cubic bubble bound and the
Aizenman–Fernández differential inequality. No assumption on critical divergence. -/

namespace FieldInterval
noncomputable section

open Real

/-- Two analytic inputs on the subcritical interval. The integrals, Ising
interpretation, and thermodynamic limits are outside this lemma. -/
structure Susceptibility (c : ℝ) (X : ℝ → ℝ) : Prop where
  positive : ∀ t, 1/5 ≤ t → t < c → 0 < X t
  estimates : ∀ t, 1/5 ≤ t → t < c →
    ∃ B v : ℝ, 0 ≤ B ∧ HasDerivAt X v t ∧
      6 * X t ^ 2 ≤ (1 + 12*t*B)*v ∧
      B ≤ 2 * √(X t) / (3 * π^2 * t * √t) + 3/(10*t)

def gamma : ℝ := 8 * √5 / (3 * π^2)

theorem gamma_pos : 0 < gamma := by unfold gamma; positivity

theorem gamma_lt : gamma < 0.61 := by
  unfold gamma
  rw [div_lt_iff₀ (by positivity)]
  have hs : √5 < (2.237 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  nlinarith [Real.pi_gt_d2]

theorem bubble_to_deriv {t x B v : ℝ} (ht : 1/5 ≤ t) (hx : 0 < x)
    (hne : 0 ≤ B) (haf : 6*x^2 ≤ (1+12*t*B)*v)
    (hb : B ≤ 2*√x/(3*π^2*t*√t) + 3/(10*t)) :
    x^2 ≤ (23/30 + gamma/2 * √x) * v := by
  have ht' : 0 < t := by linarith
  have hs : 1 ≤ √5 * √t := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hv : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) haf) (by positivity)
  have h1 : 1 + 12*t*B ≤ 6*(23/30 + gamma/2 * √x) := by
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 12*t by positivity)) 1).trans
    unfold gamma
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)]
  linarith only [haf, mul_le_mul_of_nonneg_right h1 hv.le]

def potential (X : ℝ → ℝ) (t : ℝ) : ℝ := t + (23/30)/X t + gamma/√(X t)

theorem Susceptibility.potential_derivative {c t : ℝ} {X : ℝ → ℝ}
    (H : Susceptibility c X) (ht : 1/5 ≤ t) (hct : t < c) :
    ∃ d, HasDerivAt (potential X) d t ∧ d ≤ 0 := by
  obtain ⟨B, v, hne, hv, haf, hb⟩ := H.estimates t ht hct
  have hx := H.positive t ht hct
  have hs := Real.sqrt_pos.mpr hx
  have hbound := bubble_to_deriv ht hx hne haf hb
  have d1 := (hasDerivAt_const t (23/30 : ℝ)).div hv hx.ne'
  have d2 := (hasDerivAt_const t gamma).div (hv.sqrt hx.ne') hs.ne'
  refine ⟨_, ((hasDerivAt_id' t).add d1).add d2, ?_⟩
  simp only [zero_mul, zero_sub, Real.sq_sqrt hx.le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hbound hs.le,
    congrArg (fun r : ℝ => gamma * v * r) (Real.sq_sqrt hx.le)]

theorem Susceptibility.distance {c t : ℝ} {X : ℝ → ℝ}
    (H : Susceptibility c X) (ht : 1/5 ≤ t) (hct : t < c) :
    c - t ≤ (23/30)/X t + gamma/√(X t) := by
  have D : ∀ s ∈ Set.Ico (1/5) c, DifferentiableAt ℝ (potential X) s ∧
      deriv (potential X) s ≤ 0 := by
    intro s h
    obtain ⟨d,hd,hd'⟩ := H.potential_derivative h.1 h.2
    exact ⟨hd.differentiableAt, hd.deriv.trans_le hd'⟩
  have anti : AntitoneOn (potential X) (Set.Ico (1/5) c) :=
    antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun s hs => (D s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (D s (interior_subset hs)).1.differentiableWithinAt)
      (fun s hs => (D s (interior_subset hs)).2)
  have above : ∀ s ∈ Set.Ico (1/5) c, s < potential X s := by
    intro s hs
    have hx := H.positive s hs.1 hs.2
    have hg := gamma_pos
    exact lt_trans (lt_add_of_pos_right _ (by positivity)) (lt_add_of_pos_right _ (by positivity))
  suffices c ≤ potential X t by unfold potential at this; linarith
  by_contra! h
  obtain ⟨s,h1,h2⟩ := exists_between h
  have hs := (above t ⟨ht,hct⟩).trans h1
  have hm : s ∈ Set.Ico (1/5) c := ⟨ht.trans hs.le, h2⟩
  exact (above s hm).not_ge ((anti ⟨ht,hct⟩ hm hs.le).trans h1.le)

theorem Susceptibility.relaxed {c t : ℝ} {X : ℝ → ℝ}
    (H : Susceptibility c X) (ht : 1/5 ≤ t) (hct : t < c) :
    c - t < 5/6 * (X t)⁻¹ + 0.61 * √((X t)⁻¹) := by
  have h := H.distance ht hct
  have hx := H.positive t ht hct
  rw [Real.sqrt_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact h.trans_lt (add_lt_add (div_lt_div_of_pos_right (by norm_num) hx)
    (div_lt_div_of_pos_right gamma_lt (Real.sqrt_pos.mpr hx)))

end
end FieldInterval
