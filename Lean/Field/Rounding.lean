import Field.Grid

/-! The three exact radical tests and the sharper odd-series logarithm tail. -/

namespace FieldInterval
noncomputable section

open Real Finset

theorem V_fifth {L : ℕ} (hL : 0 < L) : V L ^ 5 * (L:ℝ)^4 = d₀^5 := by
  have hp : (0 : ℝ) < L := by positivity
  unfold V
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, z_fifth]
  field_simp

theorem root_test {L : ℕ} (hL : 0 < L) (hz : z L < 0.059)
    {r : ℝ} (hr : 0 ≤ r) :
    r ≤ factor L ↔ (6/5:ℝ)^10 ≤ (L:ℝ)^2*(1-r^2)^5 := by
  have hq : 0 ≤ 1 - q L^2 := by linarith [q_sq L]
  have hmono : StrictMono (fun u : ℝ => (L:ℝ)^2*u^5) := by
    intro x y h
    exact mul_lt_mul_of_pos_left ((show Odd 5 by decide).strictMono_pow h) (by positivity)
  have he : (6/5:ℝ)^10 = (L:ℝ)^2*(q L ^ 2)^5 := by
    have hh := congrArg (fun u : ℝ => u^2) (q_fifth hL)
    dsimp at hh
    rw [mul_pow, ← pow_mul, ← pow_mul] at hh
    rw [← pow_mul]
    exact hh.symm
  rw [he, ← show (q L^2 ≤ 1-r^2) ↔ _ from
    (hmono.le_iff_le (a := q L^2) (b := 1-r^2)).symm]
  unfold factor
  rw [Real.le_sqrt hr hq]
  constructor <;> intro H <;> linarith

theorem V_test {L : ℕ} (hL : 0 < L) (r : ℝ) :
    r ≤ V L ↔ (L:ℝ)^4 * r^5 ≤ d₀^5 := by
  have hmono : StrictMono (fun u : ℝ => (L:ℝ)^4*u^5) := by
    intro x y h
    exact mul_lt_mul_of_pos_left ((show Odd 5 by decide).strictMono_pow h) (by positivity)
  rw [← hmono.le_iff_le (a := r) (b := V L)]
  simp only [mul_comm ((L:ℝ)^4) (V L^5), V_fifth hL]

theorem sqrtV_test {L : ℕ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ √(V L) ↔ (L:ℝ)^4 * r^10 ≤ d₀^5 := by
  rw [Real.le_sqrt hr (V_pos hL).le, V_test hL, ← pow_mul]

def logPoly (n : ℕ) (u : ℝ) := ∑ i ∈ range n, u^(2*i+1)/(2*(i:ℝ)+1)

theorem log_tail {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (n : ℕ) :
    1/2 * log ((1+u)/(1-u)) - logPoly n u ≤
      u^(2*n+1)/((2*(n:ℝ)+1)*(1-u^2)) := by
  let C := (2*(n:ℝ)+1)*(1-u^2)
  have hu2 : 0 < 1-u^2 := by nlinarith
  have hp : 0 < C := by unfold C; positivity
  let f := fun t : ℝ => t^(2*n+1)/C - (1/2 * log ((1+t)/(1-t)) - logPoly n t)
  have D : ∀ t ∈ Set.Icc 0 u, DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    intro t ht
    have ht0 := ht.1
    have htu := ht.2
    have hs := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
      (show -1 < t by linarith) (htu.trans_lt hu')
    have hd := ((hasDerivAt_pow (2*n+1) t).div_const C).sub hs
    refine ⟨hd.differentiableAt, ?_⟩
    refine le_trans ?_ hd.deriv.ge
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_mul]
    rw [sub_nonneg, div_le_div_iff₀ (by nlinarith) hp]
    unfold C
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htu 2)
      (show 0 ≤ (2*(n:ℝ)+1)*(t^2)^n by positivity)
    linarith only [he]
  have hm := monotoneOn_of_deriv_nonneg (f := f) (convex_Icc 0 u)
    (fun s hs => (D s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (D s (interior_subset hs)).1.differentiableWithinAt)
    (fun s hs => (D s (interior_subset hs)).2)
  have he := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hz : f 0 = 0 := by simp [f,logPoly]
  rw [hz] at he
  exact sub_nonneg.mp he

end

open Real Finset

/-- A rational enclosure of K(y). Here n counts included odd powers. -/
def logBox (n : ℕ) (y : ℚ) : ℚ × ℚ :=
  let u := (1-y)/(1+y)
  let s := (∑ i ∈ range n, u^(2*i+1)/(2*(i:ℚ)+1))/2
  (s, s + u^(2*n+1)/(2*(2*(n:ℚ)+1)*(1-u^2)))

theorem logBox_contains {y : ℚ} (h : y ∈ Set.Icc (4/11) (4/9)) (n : ℕ) :
    K y ∈ Set.Icc ((logBox n y).1 : ℝ) ((logBox n y).2 : ℝ) := by
  have hp := (Rat.cast_le (K := ℝ)).mpr h.1
  have hq := (Rat.cast_le (K := ℝ)).mpr h.2
  push_cast at hp hq
  let u := (1-(y:ℝ))/(1+(y:ℝ))
  have hy : 0 < (y:ℝ) := by linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu' : u < 1 := (div_lt_iff₀ (by linarith : 0 < 1+(y:ℝ))).mpr (by linarith)
  have he : (1+u)/(1-u) = (y:ℝ)⁻¹ := by
    rw [div_eq_iff (by linarith)]
    unfold u
    field_simp
    ring
  have lo : logPoly n u ≤ 1/2 * log ((1+u)/(1-u)) :=
    Real.sum_range_le_log_div hu hu' n
  have hi := log_tail hu hu' n
  rw [he, Real.log_inv] at lo hi
  simp only [Set.mem_Icc, K, logBox]
  push_cast
  change logPoly n u / 2 ≤ -log (y:ℝ) / 4 ∧
    -log (y:ℝ) / 4 ≤ logPoly n u / 2 + u^(2*n+1)/(2*(2*(n:ℝ)+1)*(1-u^2))
  refine ⟨by linarith only [lo], ?_⟩
  have hD : 0 < 1 - u^2 := by nlinarith
  have hs : u^(2*n+1)/(2*(2*(n:ℝ)+1)*(1-u^2)) =
      (u^(2*n+1)/((2*(n:ℝ)+1)*(1-u^2)))/2 := by field_simp
  rw [hs]
  linarith only [hi]

/-- A fixed logarithmic number of terms suffices for the stated tolerance. -/
theorem logBox_precision {y : ℚ} (h : y ∈ Set.Icc (4/11) (4/9))
    (D : ℕ) (hD : 0 < D) :
    let p := logBox (Nat.clog 2 D) y
    p.2 - p.1 ≤ 1/(D : ℚ) := by
  let n := Nat.clog 2 D
  let u := (1-y)/(1+y)
  have hy : 0 < y := by linarith [h.1]
  have hu : 0 ≤ u := div_nonneg (by linarith [h.2]) (by positivity)
  have hu' : u ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 1+y)).mpr (by linarith [h.1])
  have hs : 1 ≤ 2*(2*(n:ℚ)+1)*(1-u^2) := by
    have hu2 : 3/4 ≤ 1 - u^2 := by nlinarith
    nlinarith only [hu2, mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (show 0 ≤ 1-u^2 by linarith)]
  simp only [logBox,add_sub_cancel_left]
  apply le_trans (div_le_self (pow_nonneg hu (2*n+1)) hs)
  apply (pow_le_pow_left₀ hu hu' (2*n+1)).trans
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have hn : D ≤ 2^n := Nat.le_pow_clog (by decide : 1 < 2) _
  exact_mod_cast hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 2*n+1))

end FieldInterval
