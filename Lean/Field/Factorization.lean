import Field.Model

/-! # From paired Lee–Yang factors to the finite magnetization identity
The circle theorem enters as a factorization of the partition function.
The derivative identity is proved from both the spin sum and this product.
-/
noncomputable section
namespace FieldInterval.Torus
open Finset Real MeasureTheory Filter Set Topology Polynomial
open LeeYang (Roots activity poisson)

def pair (θ h : ℝ) := exp (2*h) + exp (-(2*h)) - 2*cos θ

structure Factorization (d n : ℕ) (t : ℝ) (p : Roots) : Prop where
  degree : size d n = 2*((p.size:ℝ)+1)
  product : ∃ c : ℝ, ∀ h, partition d n t h = c * ∏ i, pair (p.angle i) h

theorem partition_pos (d n : ℕ) (t h : ℝ) : 0 < partition d n t h :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem spin_deriv (d n : ℕ) (t h : ℝ) : HasDerivAt (partition d n t)
    (∑ s : Spins d n, total s * gibbs t h s) h := by
  unfold partition gibbs
  apply HasDerivAt.fun_sum (A := fun s x => exp (t*bonds s+x*total s))
  intro s _
  convert (((hasDerivAt_id' h).mul_const (total s)).const_add (t*bonds s)).exp using 1
  ring

theorem pair_deriv (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (pair θ) (2 * poisson (exp (-2*h)) θ * pair θ h) h := by
  have hp := (hasDerivAt_id' h).const_mul (2:ℝ)
  have he : 0 < exp (2*h) := exp_pos _
  have hx : 1 < exp (2*h) := one_lt_exp_iff.mpr (by linarith)
  have hd : 0 < (exp (2*h))^2 - 2 * cos θ * exp (2*h) + 1 := by
    nlinarith [mul_le_mul_of_nonneg_right (cos_le_one θ) he.le,
      sq_pos_of_pos (sub_pos.mpr hx)]
  have hn : 0 < 1-2*(exp (2*h))⁻¹*cos θ+((exp (2*h))⁻¹)^2 := by
    field_simp
    nlinarith
  unfold pair poisson
  convert (hp.exp.add hp.neg.exp).sub_const (2*cos θ) using 1
  simp only [Pi.neg_apply, neg_mul,exp_neg]
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hn.ne']
  field_simp
  ring

theorem pairs_deriv (p : Roots) {h : ℝ} (hh : 0 < h)
    (S : Finset (Fin (p.size+1))) :
    HasDerivAt (fun x => ∏ i ∈ S, pair (p.angle i) x)
      (2*(∑ i ∈ S, poisson (exp (-2*h)) (p.angle i)) * ∏ i ∈ S, pair (p.angle i) h) h := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const h (1:ℝ)
  | @insert i S hn ih =>
    simp only [prod_insert hn,sum_insert hn]
    convert (pair_deriv (p.angle i) hh).mul ih using 1
    ring

theorem mag_eq {d n : ℕ} {t h : ℝ} {p : Roots} (H : Factorization d n t p)
    (hh : 0 < h) : mag d n t h = p.mag (tanh h) := by
  obtain ⟨c,hc⟩ := H.product
  have hu := (pairs_deriv p hh univ).const_mul c
  rw [← funext hc] at hu
  have hd := (spin_deriv d n t h).unique hu
  have hp := partition_pos d n t h
  rw [hc] at hp
  rw [mag,hd,H.degree,hc,LeeYang.Roots.mag,LeeYang.Roots.mass,LeeYang.activity_eq]
  rw [div_eq_iff (by positivity)]
  field_simp

end FieldInterval.Torus
