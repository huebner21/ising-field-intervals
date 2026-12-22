import Field.Interval

/-! Higher-dimensional cubic-root threshold and sign bisection. -/
namespace FieldInterval.Higher
open Real

def j (d L : ℕ) : ℕ := if d = 4 then (Nat.log 2 L).succ else 1

def y₀ (d : ℕ) : ℚ := (((d : ℚ)-1)/d)^2

def sign (d L : ℕ) (U : ℚ → ℚ) (y : ℚ) : ℚ := L * U y ^ 3 - j d L

def bracket (d L : ℕ) (U : ℚ → ℚ) : ℚ × ℚ :=
  let f := sign d L U
  if 0 ≤ f (y₀ d) then (y₀ d,y₀ d)
  else if f (1/3) ≤ 0 then (1/3,1/3)
  else bisect f (Nat.clog 2 L) (y₀ d) (1/3)

theorem y₀_range {d : ℕ} (hd : 4 ≤ d) : 1/3 ≤ y₀ d ∧ y₀ d ≤ 1 := by
  have h : (4:ℚ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℚ) < d := by linarith
  have h1 : (3:ℚ)/4 ≤ (d-1 : ℚ)/d := (le_div_iff₀ hp).mpr (by linarith)
  have h2 : (d-1 : ℚ)/d ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  unfold y₀
  constructor <;> nlinarith

theorem bracket_spec {d L : ℕ} (hd : 4 ≤ d) (U : ℚ → ℚ) :
    let p := bracket d L U
    1/3 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ y₀ d ∧
    (p.1 = y₀ d ∨ sign d L U p.1 ≤ 0) ∧ (p.2 = 1/3 ∨ 0 ≤ sign d L U p.2) ∧
    (p.1 - p.2) * L ≤ 1 := by
  obtain ⟨hl,hu⟩ := y₀_range hd
  simp only [bracket]
  split
  · rename_i h
    exact ⟨hl, le_rfl, le_rfl, Or.inl rfl, Or.inr h, by norm_num⟩
  · rename_i ha
    split
    · rename_i h
      exact ⟨le_rfl, le_rfl, hl, Or.inr h, Or.inl rfl, by norm_num⟩
    · rename_i hb
      obtain ⟨hl', hm, hu', hx, hy, hw⟩ :=
        bisect_spec (sign d L U) (Nat.clog 2 L) (y₀ d) (1/3) hl
          (le_of_not_ge ha) (le_of_not_ge hb)
      have hh : (L : ℚ) ≤ 2 ^ Nat.clog 2 L := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) L
      exact ⟨hl', hm, hu', Or.inr hx, Or.inr hy, (mul_le_mul_of_nonneg_left hh
        (sub_nonneg.mpr hm)).trans (hw.trans (by linarith))⟩

noncomputable section

def threshold (d L : ℕ) := ((j d L : ℝ) / L) ^ (1/3 : ℝ)
def weight (d : ℕ) (x : ℝ) : ℝ := if d = 4 then 1 + log x else 1

theorem j_one (d L : ℕ) : 1 ≤ (j d L : ℝ) := by
  unfold j
  split <;> simp

theorem log_le_j {L : ℕ} (hL : 0 < L) : log (L : ℝ) ≤ j 4 L := by
  have hp : (0 : ℝ) < L := by positivity
  have h : (L:ℝ) ≤ 2 ^ (j 4 L) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hs := Real.log_le_log hp h
  rw [Real.log_pow] at hs
  have hw : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact hs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hw)

theorem threshold_pos {L : ℕ} (d : ℕ) (hL : 0 < L) : 0 < threshold d L := by
  have hj : (0:ℝ) < j d L := zero_lt_one.trans_le (j_one d L)
  unfold threshold
  positivity

theorem threshold_cube {L : ℕ} (d : ℕ) (hL : 0 < L) :
    (L:ℝ) * threshold d L ^ 3 = j d L := by
  unfold threshold
  have hl : (0:ℝ) < L := by positivity
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

theorem sign_spec {d L : ℕ} (hL : 0 < L) (U : ℚ → ℚ) (y : ℚ) :
    (sign d L U y ≤ 0 ↔ (U y : ℝ) ≤ threshold d L) ∧
    (0 ≤ sign d L U y ↔ threshold d L ≤ (U y : ℝ)) := by
  have h : (0 : ℝ) < L := by positivity
  have hmono : StrictMono (fun u : ℝ => (L : ℝ) * u^3) := by
    intro x y hxy
    exact mul_lt_mul_of_pos_left ((show Odd 3 by decide).strictMono_pow hxy) h
  rw [← hmono.le_iff_le (a := (U y : ℝ)) (b := threshold d L),
      ← hmono.le_iff_le (a := threshold d L) (b := (U y : ℝ))]
  simp only [threshold_cube d hL, sign, sub_nonpos, sub_nonneg]
  constructor <;> rw [← Rat.cast_le (K := ℝ)] <;> push_cast <;> rfl

theorem order_gap {L : ℕ} (d : ℕ) (hL : 0 < L) : 1/(L:ℝ) ≤ threshold d L ^ 2 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < L := by positivity
  rcases le_total (threshold d L) 1 with h|h
  · have hs : threshold d L ^ 3 ≤ threshold d L ^ 2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) h
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hs hp.le, threshold_cube d hL, j_one d L]
  · have h1 : 1/(L:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    nlinarith

theorem weight_le {d L : ℕ} {x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    weight d x ≤ j d L + x/L := by
  have hl : (0:ℝ) < L := by positivity
  unfold weight
  split
  · rename_i h
    subst d
    have hu := Real.log_le_sub_one_of_pos (div_pos hx hl)
    rw [Real.log_div hx.ne' hl.ne'] at hu
    linarith only [hu, log_le_j hL]
  · exact (j_one d L).trans (le_add_of_nonneg_right (by positivity))

theorem upper_loss {d L : ℕ} {x u C : ℝ} (hL : 0 < L) (hx : 0 < x) (hC : 0 ≤ C)
    (hu : threshold d L ≤ u) (hcomp : u ≤ (1.3801/L)*x) :
    C * weight d x / x ≤ 3*C*threshold d L ^ 2 := by
  have hl : (0:ℝ) < L := by positivity
  have hm : (L:ℝ)*threshold d L ≤ 1.3801*x := by
    refine (mul_le_mul_of_nonneg_left (hu.trans hcomp) hl.le).trans ?_
    field_simp
    exact le_rfl
  have hj : (j d L : ℝ) ≤ 1.3801*x*threshold d L ^ 2 := by
    rw [← threshold_cube d hL]
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (threshold d L))]
  have hh : x/L ≤ x*threshold d L ^ 2 := by
    rw [div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_left (order_gap d hL) hx.le
  have hw : weight d x ≤ 3*x*threshold d L ^ 2 := by
    linarith only [weight_le (d := d) hL hx, hj, hh, mul_nonneg hx.le (sq_nonneg (threshold d L))]
  rw [div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_left hw hC]

theorem geometry {d L : ℕ} (hd : 4 ≤ d) (hL : 0 < L) (U : ℚ → ℚ) :
    let p := bracket d L U
    0 ≤ K p.1 ∧ K p.1 ≤ K p.2 ∧ K p.2 ≤ 1 ∧
    K p.2 - K p.1 ≤ threshold d L ^ 2 := by
  obtain ⟨hl, hm, hu, _, _, hw⟩ := bracket_spec (L := L) hd U
  let p := bracket d L U
  have hx : (p.1 : ℝ) ≤ 1 := by exact_mod_cast hu.trans (y₀_range hd).2
  have hy : (1/3 : ℝ) ≤ p.2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at h
    exact h
  have hxy : (p.2 : ℝ) ≤ p.1 := by exact_mod_cast hm
  have hp : (0 : ℝ) < p.2 := by linarith
  have hq : (0 : ℝ) < p.1 := by linarith
  have hpy := Real.log_le_log hp hxy
  have hpx := Real.log_le_log hq hx
  rw [Real.log_one] at hpx
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hb
  have hinv : (p.2 : ℝ)⁻¹ ≤ 3 := by rw [← one_div,div_le_iff₀ hp]; linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hlog
  have hdiv : (p.1 : ℝ) / p.2 ≤ 1 + 3 * ((p.1 : ℝ) - p.2) := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hxy)]
  change 0 ≤ K p.1 ∧ K p.1 ≤ K p.2 ∧ K p.2 ≤ 1 ∧ K p.2 - K p.1 ≤ _
  unfold K
  refine ⟨by linarith only [hpx], by linarith only [hpy], by linarith only [hb,hinv], ?_⟩
  have hw' := (Rat.cast_le (K := ℝ)).mpr hw
  push_cast at hw'
  have gap : (p.1 : ℝ) - p.2 ≤ 1/L := (le_div_iff₀ (by positivity)).mpr hw'
  linarith only [hlog, hdiv, hxy, gap, order_gap d hL]

def root (d L : ℕ) := √(1 - threshold d L ^ 2)

/-- A convenient all-orders enlargement of the paper's upper loss. -/
def interval (d L : ℕ) (C : ℝ) (U : ℚ → ℚ) : ℝ × ℝ :=
  let p := bracket d L U
  (max (K (y₀ d)) (K p.1 * root d L),
   min (K (1/3)) (K p.2 + 3*C*threshold d L ^ 2))

theorem root_gap (d L : ℕ) : 1 - root d L ≤ threshold d L ^ 2 := by
  unfold root
  by_cases h : 0 ≤ 1 - threshold d L ^ 2
  · have hs : √(1 - threshold d L ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg (threshold d L)]⟩
    nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg (1 - threshold d L ^ 2)]
  · linarith [Real.sqrt_nonneg (1 - threshold d L ^ 2)]

theorem width {d L : ℕ} (hd : 4 ≤ d) (hL : 0 < L) (C : ℝ) (U : ℚ → ℚ) :
    let I := interval d L C U
    I.2 - I.1 ≤ (2+3*C)*threshold d L ^ 2 := by
  obtain ⟨hp, hm, hu, hgap⟩ := geometry hd hL U
  have hs := mul_le_mul_of_nonneg_left (root_gap d L) hp
  have ht := mul_le_of_le_one_left (sq_nonneg (threshold d L)) (hm.trans hu)
  simp only [interval]
  apply le_trans (sub_le_sub (min_le_right _ _) (le_max_right _ _))
  linarith only [hs, ht, hgap]

structure Inputs (d L : ℕ) (U : ℚ → ℚ) (c C : ℝ) (M X : ℝ → ℝ) : Prop where
  start : c ∈ Set.Icc (K (y₀ d)) (K (1/3))
  nonneg : 0 ≤ c
  coeff : 0 ≤ C
  ordered : ∀ y ∈ Set.Icc (1/3) (y₀ d), c < K y →
    0 ≤ M (K y) ∧ 1 - (c/K y)^2 ≤ M (K y)^2 ∧ M (K y) ≤ (U y : ℝ)
  subcritical : ∀ y ∈ Set.Icc (1/3) (y₀ d), K y < c →
    0 < X (K y) ∧ c - K y ≤ C * weight d (X (K y)) / X (K y) ∧
      (U y : ℝ) ≤ (1.3801/L)*X (K y)

theorem contains {d L : ℕ} (hd : 4 ≤ d) (hL : 0 < L) {U : ℚ → ℚ} {c C : ℝ} {M X : ℝ → ℝ}
    (H : Inputs d L U c C M X) : c ∈ Set.Icc (interval d L C U).1 (interval d L C U).2 := by
  obtain ⟨hl,hm,hu,hx,hy,_⟩ := bracket_spec (L := L) hd U
  obtain ⟨hp,_,_,_⟩ := geometry hd hL U
  have ha := H.start.1
  have hb := H.start.2
  simp only [interval,Set.mem_Icc,max_le_iff,le_min_iff]
  refine ⟨⟨ha,?_⟩,hb,?_⟩
  · by_cases h : c < K (bracket d L U).1
    · obtain ⟨hn,hs,hbnd⟩ := H.ordered _ ⟨hl.trans hm,hu⟩ h
      have hh := (sign_spec (d := d) hL U _).1.mp
        (hx.resolve_left (fun e => h.not_ge ((congrArg K e).trans_le ha)))
      have ht := H.nonneg.trans_lt h
      rw [mul_comm, ← le_div_iff₀ ht]
      apply Real.sqrt_le_iff.mpr
      exact ⟨div_nonneg H.nonneg ht.le, by linarith [pow_le_pow_left₀ hn (hbnd.trans hh) 2]⟩
    · apply (mul_le_of_le_one_right hp _).trans (le_of_not_gt h)
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg (threshold d L)]⟩
  · by_cases h : K (bracket d L U).2 < c
    · obtain ⟨hn,hs,hbnd⟩ := H.subcritical _ ⟨hl, hm.trans hu⟩ h
      have hh := (sign_spec (d := d) hL U _).2.mp
        (hy.resolve_left (fun e => h.not_ge (hb.trans_eq (congrArg K e).symm)))
      linarith only [hs.trans (upper_loss hL hn H.coeff hh hbnd)]
    · have hC := H.coeff
      exact (le_of_not_gt h).trans (le_add_of_nonneg_right (by positivity))

theorem j_bound {L : ℕ} (d : ℕ) (hL : 0 < L) :
    (j d L : ℝ) ≤ 2 * weight d L := by
  unfold j weight
  split
  · have hh : (2:ℝ) ^ Nat.log 2 L ≤ L := by exact_mod_cast Nat.pow_log_le_self 2 hL.ne'
    have h := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at h
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hu
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 L)]
  · norm_num

theorem rate {d L : ℕ} (hL : 0 < L) :
    threshold d L ^ 2 ≤ 2 * (weight d L / L) ^ (2/3:ℝ) := by
  have hp := j_one d L
  have hj := j_bound d hL
  have hw : 0 ≤ weight d L := by linarith
  have hl : (0:ℝ) < L := by positivity
  unfold threshold
  rw [← Real.rpow_mul_natCast (by positivity), show (1/3:ℝ) * ↑(2:ℕ) = 2/3 by norm_num]
  have h : (j d L : ℝ) / L ≤ 2 * (weight d L / L) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hj hl.le
  apply (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 2/3)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (2/3:ℝ) ≤ 1)
  rw [Real.rpow_one] at he
  exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The rate has weight 1 + log L in dimension four and 1 above four. -/
theorem higher_interval {d L : ℕ} (hd : 4 ≤ d) (hL : 0 < L) {U : ℚ → ℚ} {c C : ℝ}
    {M X : ℝ → ℝ} (H : Inputs d L U c C M X) :
    let I := interval d L C U
    c ∈ Set.Icc I.1 I.2 ∧
      I.2 - I.1 ≤ (4+6*C)*(weight d L / L) ^ (2/3:ℝ) := by
  refine ⟨contains hd hL H, (width hd hL C U).trans ?_⟩
  have hC := H.coeff
  have h := mul_le_mul_of_nonneg_left (rate (d := d) hL)
    (show 0 ≤ 2+3*C by positivity)
  linarith only [h]

end
end FieldInterval.Higher
