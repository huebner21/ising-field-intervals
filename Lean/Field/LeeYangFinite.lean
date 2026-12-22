import Field.LeeYang
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Conjugate pairs of Lee–Yang roots and their empirical laws

The finite-volume input consists of the angles of the conjugate pairs.
The root formula is in the field activity z = (1−u)/(1+u), u = tanh h.
Each finite high-field coefficient is a normalized power sum, proved
below by expansion of the root formula.
-/
noncomputable section
namespace FieldInterval.LeeYang
open Real MeasureTheory Filter Set Topology

abbrev Segment := Icc (0:ℝ) 1

def fold (θ : ℝ) : Segment := ⟨cos (θ/2)^2, sq_nonneg _, by
  nlinarith [Real.sin_sq_add_cos_sq (θ/2), sq_nonneg (sin (θ/2))]⟩

def activity (u : ℝ) := (1-u)/(1+u)
def poisson (z θ : ℝ) := (1-z^2)/(1-2*z*cos θ+z^2)

theorem activity_eq (h : ℝ) : activity (tanh h) = exp (-2*h) := by
  have hp := Real.exp_pos h
  have hn := Real.exp_pos (-h)
  rw [activity, Real.tanh_eq, show -2*h = -h-h by ring, Real.exp_sub]
  have hsum : 0 < 1 + (exp h - exp (-h))/(exp h + exp (-h)) := by
    rw [← neg_lt_iff_pos_add', lt_div_iff₀ (by positivity)]
    linarith
  field_simp
  ring

theorem poisson_eq {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    poisson (activity u) θ = R u (fold θ) := by
  have hcos : cos θ = 2 * cos (θ/2)^2 - 1 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.cos_two_mul (θ/2)
  have hnum : 1 - activity u ^ 2 = 4*u / (1+u)^2 := by
    unfold activity; field_simp; ring
  have hden : 1 - 2*activity u*cos θ + activity u ^ 2 =
      (4 * (1-(1-u^2)*(fold θ:ℝ))) / (1+u)^2 := by
    rw [hcos]
    simp only [activity, fold]
    field_simp
    ring
  rw [poisson,hnum,hden,div_div_div_cancel_right₀ (by positivity : (1+u)^2 ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
  rfl

structure Roots where
  size : ℕ
  angle : Fin (size+1) → ℝ

namespace Roots
variable (p : Roots)

def mass := 1 / ((p.size:ℝ)+1)
def mag (u : ℝ) := p.mass * ∑ i, poisson (activity u) (p.angle i)
def row (j : ℕ) := p.mass * ∑ i, (fold (p.angle i) : ℝ)^j

theorem mass_pos : 0 < p.mass := by unfold mass; positivity

theorem total : ∑ _i : Fin (p.size+1), p.mass = 1 := by
  simp [mass]
  field_simp

def empirical : ProbabilityMeasure Segment :=
  ⟨∑ i, ENNReal.ofReal p.mass • Measure.dirac (fold (p.angle i)), by
    constructor
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => p.mass_pos.le),p.total,ENNReal.ofReal_one]⟩

theorem integral (f : Segment → ℝ) :
    (∫ x, f x ∂(p.empirical : Measure Segment)) =
      p.mass * ∑ i, f (fold (p.angle i)) := by
  let d := fun i => ENNReal.ofReal p.mass • Measure.dirac (fold (p.angle i))
  have hi (i) : Integrable f (d i) :=
    (integrable_dirac (by simp : ‖f (fold (p.angle i))‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂(∑ i, d i)) = _
  rw [integral_finset_sum_measure (fun i _ => hi i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold d
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal p.mass_pos.le, smul_eq_mul]

theorem integral_field {u : ℝ} (hu : 0 < u) :
    (∫ x, R u x ∂(p.empirical : Measure Segment)) = p.mag u := by
  rw [p.integral, mag]
  simp_rw [poisson_eq hu]

theorem integral_power (j : ℕ) :
    (∫ x, (x:ℝ)^j ∂(p.empirical : Measure Segment)) = p.row j :=
  p.integral (fun x => (x:ℝ)^j)

/-- The folded moments are exactly the coefficients of m(u)/u in 1−u². -/
theorem series {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => p.row j * (1-u^2)^j) (p.mag u/u) := by
  have h0 := hu.1
  have h1 := hu.2
  have hs : 0 ≤ 1-u^2 := by nlinarith
  have hm (x : Segment) : HasSum
      (fun j : ℕ => (x:ℝ)^j * (1-u^2)^j) (R u x/u) := by
    have H := hasSum_geometric_of_lt_one (mul_nonneg hs x.property.1)
      (by linarith [denom_pos h0 h1.le x.property.2] : (1-u^2)*(x:ℝ) < 1)
    rw [R, div_eq_mul_inv u, mul_comm u, mul_div_cancel_right₀ _ h0.ne']
    exact H.congr_fun (fun j => by rw [mul_pow,mul_comm])
  have H := hasSum_sum (s := Finset.univ)
    (f := fun i j => (fold (p.angle i) : ℝ)^j * (1-u^2)^j)
    (a := fun i => R u (fold (p.angle i))/u) (fun i _ => hm (fold (p.angle i)))
  have ht := H.mul_left p.mass
  simp only [mag,poisson_eq h0,row, mul_assoc]
  simpa only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc] using ht

end Roots

end FieldInterval.LeeYang
