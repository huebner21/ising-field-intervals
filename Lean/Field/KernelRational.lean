import Field.Kernel

/-! # Rational coefficients of the extremal comparison polynomial

The two normalized amplitudes need not be rational. Their two squares
and their product are rational, which suffices before both exact divisions.
-/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real

private def Q (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

private theorem Q.add {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x+y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, by push_cast; rfl⟩

private theorem Q.sub {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x-y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by push_cast; rfl⟩

private theorem Q.mul {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x*y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by push_cast; rfl⟩

private theorem Q.div {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x/y) := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy
  exact ⟨a/b, by push_cast; rfl⟩

private theorem Q.sq {x : ℝ} (hx : Q x) : Q (x^2) := by rw [pow_two]; exact hx.mul hx
private theorem qone : Q 1 := ⟨1,by norm_num⟩
private theorem qtwo : Q 2 := ⟨2,by norm_num⟩

private theorem T_rat (n : ℕ) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℝ) = T n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp [T]⟩
  | one => exact ⟨1-2*X, by simp [T, Polynomial.map_ofNat]⟩
  | more n h0 h1 =>
    obtain ⟨p,hp⟩ := h0
    obtain ⟨q,hq⟩ := h1
    exact ⟨2*(1-2*X)*q-p, by simp [T, Polynomial.map_ofNat, hq, hp]⟩

variable {L : ℕ} {w : ℝ}

private theorem trig_rat (h : Valid L w) (hq : Q w) :
    Q (sin (L * arcsin w)^2) ∧ Q (α L w ^ 2) ∧ Q (β L w ^ 2) ∧ Q (α L w * β L w) := by
  have ht : Q (cos (2 * (L * arcsin w))) := by
    obtain ⟨p,hp⟩ := T_rat L
    rw [← T_eval, h.w_sin, ← hp]
    obtain ⟨a,ha⟩ := hq.sq
    rw [← ha]
    exact ⟨p.eval a, (eval_map_apply (algebraMap ℚ ℝ) a).symm⟩
  have hs : Q (sin (L * arcsin w)^2) := by
    rw [show sin (L * arcsin w)^2 = (1 - cos (2 * (L * arcsin w))) / 2 by
      rw [cos_two_mul_eq_one_sub]; ring]
    exact (qone.sub ht).div qtwo
  have hα : Q (α L w ^ 2) := by
    rw [α, cos_sq']; exact qone.sub hs
  have hβ : Q (β L w ^ 2) := by
    rw [β, div_pow, mul_pow, h.w_cos]
    exact (hq.sq.mul hs).div (qone.sub hq.sq)
  refine ⟨hs,hα,hβ,?_⟩
  let den := 2*w*cos (arcsin w)
  have hc : Q (cos (2 * arcsin w)) := by
    rw [cos_two_mul_eq_one_sub, h.w_sin]
    exact qone.sub (qtwo.mul hq.sq)
  have hJ (n : ℕ) : Q (sin (2 * (n * arcsin w)) / den) := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨0, by simp⟩
    | one =>
      have hn : den ≠ 0 := (mul_pos (mul_pos (by norm_num) h.hw) h.cos_pos).ne'
      rw [Nat.cast_one, one_mul, sin_two_mul, h.w_sin, div_self hn]
      exact qone
    | more n h0 h1 =>
      have he (r : ℝ) : sin (2 * ((↑(n+2 : ℕ) : ℝ) * r)) =
          2*cos (2*r)*sin (2*((↑(n+1 : ℕ) : ℝ)*r)) - sin (2*(n*r)) := by
        rw [show 2*((↑(n+2 : ℕ) : ℝ)*r) = 2*((↑(n+1 : ℕ) : ℝ)*r)+2*r by push_cast; ring,
          show 2*(n*r) = 2*((↑(n+1 : ℕ) : ℝ)*r)-2*r by push_cast; ring, sin_add, sin_sub]
        ring
      rw [he, sub_div, mul_div_assoc]
      exact ((qtwo.mul hc).mul h1).sub h0
  have he : α L w * β L w = w^2 * (sin (2 * (L * arcsin w)) / den) := by
    rw [α, β, sin_two_mul]
    unfold den
    have hw := h.hw
    have hc' := h.cos_pos
    field_simp
  rw [he]
  exact hq.sq.mul (hJ L)

private theorem H_rat (h : Valid L w) (hq : Q w) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℝ) = H L w := by
  obtain ⟨_,ha,hb,hab⟩ := trig_rat h hq
  have h₁ : Q (((α L w + β L w)/2)^2 / 2) := by
    rw [show ((α L w + β L w)/2)^2/2 =
      (α L w ^ 2 + β L w ^ 2 + 2*(α L w * β L w)) / 2^2 / 2 by ring]
    exact (((ha.add hb).add (qtwo.mul hab)).div qtwo.sq).div qtwo
  have h₂ : Q (((β L w - α L w)/2)^2 / 2) := by
    rw [show ((β L w - α L w)/2)^2/2 =
      (α L w ^ 2 + β L w ^ 2 - 2*(α L w * β L w)) / 2^2 / 2 by ring]
    exact (((ha.add hb).sub (qtwo.mul hab)).div qtwo.sq).div qtwo
  have h₃ : Q (((α L w + β L w)/2)*((β L w - α L w)/2)) := by
    rw [show ((α L w + β L w)/2)*((β L w - α L w)/2) =
      (β L w ^ 2 - α L w ^ 2) / 2^2 by ring]
    exact (hb.sub ha).div qtwo.sq
  obtain ⟨q₁,e₁⟩ := h₁
  obtain ⟨q₂,e₂⟩ := h₂
  obtain ⟨q₃,e₃⟩ := h₃
  obtain ⟨p₁,h₁'⟩ := T_rat (L+1)
  obtain ⟨p₂,h₂'⟩ := T_rat (L-1)
  obtain ⟨p₃,h₃'⟩ := T_rat 1
  obtain ⟨p₄,h₄'⟩ := T_rat L
  refine ⟨C q₁ * (1-p₁) + C q₂ * (1-p₂) + C q₃ * (p₃-p₄), ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
    Polynomial.map_one, h₁', h₂', h₃', h₄', H]
  rw [← e₁, ← e₂, ← e₃]
  rfl

/-- At every rational parameter in the first branch, both the cost and
the polynomial are rational. This extends through the threshold. -/
theorem rational (hL : 2 ≤ L) (hw : 0 < w) (hu : w < 1)
    (ha : (L:ℝ) * Real.arcsin w ≤ π/2) (hq : ∃ q : ℚ, (q : ℝ) = w) :
    ∃ p : ℚ[X], p.map (algebraMap ℚ ℝ) = majorant L w := by
  have h := Valid.mk hL hw hu ha
  have hq' : Q w := hq
  obtain ⟨P,hP⟩ := H_rat h hq'
  obtain ⟨c,hc⟩ := hq'.div (trig_rat h hq').1
  obtain ⟨s,hs⟩ := qone.sub hq'.sq
  let G := (P /ₘ (X - C 0)).comp (1 - C s * X)
  refine ⟨C c * ((G - 1) /ₘ (X - C 1)), ?_⟩
  unfold G
  rw [Polynomial.map_mul, Polynomial.map_C, map_divByMonic _ (monic_X_sub_C 1),
    Polynomial.map_sub, map_comp, map_divByMonic _ (monic_X_sub_C 0), hP]
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_zero, Polynomial.map_one, map_zero, map_one, majorant, F, scale, cost]
  rw [← hc, ← hs]
  rfl

end FieldInterval.Kernel
