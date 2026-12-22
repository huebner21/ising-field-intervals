import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Exact bisection in activity coordinates for the cubic field interval. -/

namespace FieldInterval

/-- Rational sign of the trial statistic relative to the algebraic threshold. -/
def test (L : ℕ) (U : ℚ → ℚ) (y : ℚ) : ℚ := L * U y ^ 5 - (6/5)^5

/-- Activity decreases as coupling increases. The first entry is the larger activity. -/
def bisect (f : ℚ → ℚ) : ℕ → ℚ → ℚ → ℚ × ℚ
  | 0, x, y => (x,y)
  | n+1, x, y =>
    let m := (x+y)/2
    let d := f m
    if d = 0 then (m,m)
    else if d < 0 then bisect f n m y else bisect f n x m

/-- The two endpoint exceptions and the interior bisection. -/
def trials (L : ℕ) (U : ℚ → ℚ) : ℚ × ℚ :=
  let f := test L U
  if 0 ≤ f (4/9) then (4/9,4/9)
  else if f (4/11) ≤ 0 then (4/11,4/11)
  else bisect f (6 + Nat.clog 2 L) (4/9) (4/11)

theorem bisect_spec (f : ℚ → ℚ) (n : ℕ) (x y : ℚ) (h : y ≤ x)
    (hx : f x ≤ 0) (hy : 0 ≤ f y) :
    let p := bisect f n x y
    y ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x ∧ f p.1 ≤ 0 ∧ 0 ≤ f p.2 ∧
      (p.1 - p.2) * 2^n ≤ x-y := by
  induction n generalizing x y with
  | zero => simpa [bisect] using And.intro h (And.intro hx hy)
  | succ n ih =>
    simp only [bisect, pow_succ]
    split
    · rename_i e
      exact ⟨by linarith, le_rfl, by linarith, e.le, e.ge, by simp [h]⟩
    · split
      · rename_i hd
        obtain ⟨hl, hm, hu, ha, hb, hw⟩ := ih ((x+y)/2) y (by linarith) hd.le hy
        exact ⟨hl, hm, by linarith, ha, hb, by linarith⟩
      · rename_i hd
        obtain ⟨hl, hm, hu, ha, hb, hw⟩ := ih x ((x+y)/2) (by linarith) hx (le_of_not_gt hd)
        exact ⟨by linarith, hm, hu, ha, hb, by linarith⟩

theorem trials_spec (L : ℕ) (U : ℚ → ℚ) :
    let p := trials L U
    4/11 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 4/9 ∧
    (p.1 = 4/9 ∨ test L U p.1 ≤ 0) ∧ (p.2 = 4/11 ∨ 0 ≤ test L U p.2) ∧
    (p.1 - p.2) * (64 * L) ≤ 8/99 := by
  simp only [trials]
  split
  · rename_i h
    exact ⟨by norm_num, le_rfl, le_rfl, Or.inl rfl, Or.inr h, by norm_num⟩
  · rename_i ha
    split
    · rename_i h
      exact ⟨le_rfl, le_rfl, by norm_num, Or.inr h, Or.inl rfl, by norm_num⟩
    · rename_i hb
      obtain ⟨hl, hm, hu, hx, hy, hw⟩ :=
        bisect_spec (test L U) (6 + Nat.clog 2 L) (4/9) (4/11) (by norm_num)
          (le_of_not_ge ha) (le_of_not_ge hb)
      refine ⟨hl, hm, hu, Or.inr hx, Or.inr hy, ?_⟩
      have hh : (L : ℚ) ≤ 2 ^ Nat.clog 2 L := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) L
      have hd := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm)
      rw [pow_add] at hw
      linarith

noncomputable section

def K (y : ℚ) : ℝ := -Real.log y / 4
def a : ℝ := K (4/9)
def b : ℝ := K (4/11)

theorem a_eq : a = Real.log (9/4) / 4 := by
  unfold a K
  rw [← Real.log_inv]; norm_num

theorem b_eq : b = Real.log (11/4) / 4 := by
  unfold b K
  rw [← Real.log_inv]; norm_num

theorem a_lower : (0.201 : ℝ) < a := by
  rw [a_eq]
  have h := Real.sum_range_le_log_div (x := 5/13) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem b_upper : b < (0.253 : ℝ) := by
  rw [b_eq]
  have h := Real.log_div_le_sum_range_add (x := 7/15) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem K_anti {x y : ℚ} (hy : 4/11 ≤ y) (h : y ≤ x) : K x ≤ K y := by
  have hp : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by linarith)
  unfold K
  linarith [Real.log_le_log hp (show (y : ℝ) ≤ x by exact_mod_cast h)]

theorem K_gap {x y : ℚ} (hy : 4/11 ≤ y) (h : y ≤ x) :
    K y - K x ≤ 11/16 * ((x : ℝ) - y) := by
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  push_cast at hy'
  have h' : (y : ℝ) ≤ x := by exact_mod_cast h
  have hp : 0 < (y : ℝ) := by linarith
  have hq : 0 < (x : ℝ) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hlog
  have hdiv : (x : ℝ) / y ≤ 1 + 11/4 * ((x : ℝ) - y) := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr h')]
  unfold K
  linarith

def z (L : ℕ) : ℝ := (L : ℝ) ^ (-2/5 : ℝ)
def q (L : ℕ) : ℝ := (6/5) * (L : ℝ) ^ (-1/5 : ℝ)
def d₀ : ℝ := (1.3801 : ℝ) * (5/6)
def V (L : ℕ) : ℝ := d₀ * z L ^ 2

theorem z_pos {L : ℕ} (hL : 0 < L) : 0 < z L := by unfold z; positivity
theorem q_pos {L : ℕ} (hL : 0 < L) : 0 < q L := by unfold q; positivity
theorem V_pos {L : ℕ} (hL : 0 < L) : 0 < V L := by unfold V d₀ z; positivity

theorem inv_le_z {L : ℕ} (hL : 0 < L) : (L : ℝ)⁻¹ ≤ z L := by
  have h : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

theorem q_sq (L : ℕ) : q L ^ 2 = 36/25 * z L := by
  unfold q z
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg L)]
  norm_num

theorem q_fifth {L : ℕ} (hL : 0 < L) : L * q L ^ 5 = (6/5 : ℝ)^5 := by
  unfold q
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg L)]
  rw [show (-1/5 : ℝ) * ↑(5 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have h : (0 : ℝ) < L := by positivity
  field_simp

theorem V_mul {L : ℕ} (hL : 0 < L) : L * q L * V L = 1.3801 := by
  have h₅ := q_fifth hL
  have h₂ := q_sq L
  have h₄ : q L ^ 4 = (36/25)^2 * z L ^ 2 := by rw [show 4 = 2*2 by rfl, pow_mul, h₂, mul_pow]
  rw [pow_succ (q L) 4, h₄] at h₅
  unfold V d₀
  linarith only [h₅]

theorem test_spec {L : ℕ} (hL : 0 < L) (U : ℚ → ℚ) (y : ℚ) :
    (test L U y ≤ 0 ↔ (U y : ℝ) ≤ q L) ∧ (0 ≤ test L U y ↔ q L ≤ (U y : ℝ)) := by
  have h : (0 : ℝ) < L := by positivity
  have hmono : StrictMono (fun u : ℝ => (L : ℝ) * u^5) := by
    intro x y hxy
    exact mul_lt_mul_of_pos_left ((show Odd 5 by decide).strictMono_pow hxy) h
  rw [← hmono.le_iff_le (a := (U y : ℝ)) (b := q L),
      ← hmono.le_iff_le (a := q L) (b := (U y : ℝ))]
  simp only [q_fifth hL, test, sub_nonpos, sub_nonneg]
  constructor <;> rw [← Rat.cast_le (K := ℝ)] <;> push_cast <;> rfl

theorem trial_geometry {L : ℕ} (hL : 0 < L) (U : ℚ → ℚ) :
    let p := trials L U
    a ≤ K p.1 ∧ K p.1 ≤ K p.2 ∧ K p.2 ≤ b ∧
    (K p.1 = a ∨ (U p.1 : ℝ) ≤ q L) ∧ (K p.2 = b ∨ q L ≤ (U p.2 : ℝ)) ∧
    K p.2 - K p.1 ≤ 0.001 * z L := by
  obtain ⟨hl, hm, hu, hx, hy, hw⟩ := trials_spec L U
  refine ⟨K_anti (hl.trans hm) hu, K_anti hl hm, K_anti le_rfl hl,
    hx.imp (congrArg K) (test_spec hL U _).1.mp, hy.imp (congrArg K) (test_spec hL U _).2.mp, ?_⟩
  apply (K_gap hl hm).trans
  have hw' := (Rat.cast_le (K := ℝ)).mpr hw
  push_cast at hw'
  have h : (0 : ℝ) < L := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (inv_le_z hL) (by norm_num : (0 : ℝ) ≤ 0.001))
  rw [← div_eq_mul_inv, le_div_iff₀ h]
  linarith only [hw']

end
end FieldInterval
