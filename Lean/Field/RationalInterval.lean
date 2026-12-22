import Field.Rounding
import Field.Fourier

/-! A purely rational executable variant. Approximate each radical on a dyadic
grid of mesh at most 1/D. The rational endpoints need no final grid conversion. -/

namespace FieldInterval

/-- Rational lower and upper enclosure to tolerance 1/D. -/
structure Encloses (D : ℕ) (p : ℚ × ℚ) (x : ℝ) : Prop where
  lower : (p.1:ℝ) ≤ x
  upper : x ≤ (p.2:ℝ)
  gap : (p.2:ℝ) - p.1 ≤ 1/D

def dyadic (D : ℕ) (P : ℚ → Bool) : ℚ × ℚ :=
  (bisect (fun y => if P y then 1 else -1) (Nat.clog 2 D) 1 0).swap

theorem dyadic_spec {D : ℕ} (hD : 0 < D) {P : ℚ → Bool} {x : ℝ}
    (hx : 0 ≤ x) (hx' : x < 1)
    (htest : ∀ y : ℚ, 0 ≤ y → (P y = true ↔ (y:ℝ) ≤ x)) :
    Encloses D (dyadic D P) x := by
  let f := fun y : ℚ => if P y then (1:ℚ) else -1
  have h1 : f 1 ≤ 0 := by
    have H := htest 1 zero_le_one
    simp [f,H,hx'.not_ge]
  have h0 : 0 ≤ f 0 := by
    have H := htest 0 le_rfl
    simp [f,H,hx]
  obtain ⟨hl, hm, _, ha, hb, hw⟩ := bisect_spec f (Nat.clog 2 D) 1 0 zero_le_one h1 h0
  let p := bisect f (Nat.clog 2 D) 1 0
  have hlo : (p.2:ℝ) ≤ x := by
    apply (htest p.2 hl).mp
    by_contra h
    change 0 ≤ f p.2 at hb
    norm_num [f,h] at hb
  have hhi : x ≤ (p.1:ℝ) := by
    by_contra! h
    have he := (htest p.1 (hl.trans hm)).mpr h.le
    change f p.1 ≤ 0 at ha
    norm_num [f,he] at ha
  have hg : p.1 - p.2 ≤ 1/(D : ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    have hl' : (D : ℚ) ≤ 2 ^ Nat.clog 2 D := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) D
    exact (mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hm)).trans (by simpa using hw)
  have he := (Rat.cast_le (K := ℝ)).mpr hg
  push_cast at he
  exact ⟨hlo,hhi,he⟩

def approxK (D : ℕ) (y : ℚ) := logBox (Nat.clog 2 D) y

theorem approxK_spec {D : ℕ} (hD : 0 < D) {y : ℚ} (h : y ∈ Set.Icc (4/11) (4/9)) :
    Encloses D (approxK D y) (K y) := by
  obtain ⟨hl,hu⟩ := logBox_contains h (Nat.clog 2 D)
  have hg := (Rat.cast_le (K := ℝ)).mpr (logBox_precision h D hD)
  push_cast at hg
  exact ⟨hl,hu,hg⟩

def approxFactor (D L : ℕ) := dyadic D (fun r => decide ((6/5:ℚ)^10 ≤ L^2*(1-r^2)^5))
def approxV (D L : ℕ) := dyadic D (fun r => decide ((L:ℚ)^4*r^5 ≤ (1.3801*5/6)^5))
def approxSqrtV (D L : ℕ) := dyadic D (fun r => decide ((L:ℚ)^4*r^10 ≤ (1.3801*5/6)^5))

theorem approxFactor_spec {D L : ℕ} (hD : 0 < D) (hL : 0 < L) (hz : z L < 0.059) :
    Encloses D (approxFactor D L) (factor L) := by
  have hq := q_pos hL
  have hs : 1 - q L^2 < 1 := by nlinarith
  have hn : 0 ≤ 1 - q L^2 := by linarith [q_sq L]
  apply dyadic_spec (x := factor L) hD (Real.sqrt_nonneg _) ((Real.sqrt_lt hn zero_le_one).mpr (by simpa using hs))
  intro y hy
  rw [root_test hL hz (Rat.cast_nonneg.mpr hy)]
  simp only [decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem V_lt {L : ℕ} (hL : 0 < L) (hz : z L < 0.059) : V L < 1 := by
  have hp := z_pos hL
  unfold V d₀
  nlinarith

theorem approxV_spec {D L : ℕ} (hD : 0 < D) (hL : 0 < L) (hz : z L < 0.059) :
    Encloses D (approxV D L) (V L) := by
  apply dyadic_spec hD (V_pos hL).le (V_lt hL hz)
  intro y _
  rw [V_test hL]
  simp only [decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ)]
  unfold d₀
  push_cast
  norm_num

theorem approxSqrtV_spec {D L : ℕ} (hD : 0 < D) (hL : 0 < L) (hz : z L < 0.059) :
    Encloses D (approxSqrtV D L) (Real.sqrt (V L)) := by
  have he := (Real.sqrt_lt (V_pos hL).le zero_le_one).mpr (by simpa using V_lt hL hz)
  apply dyadic_spec hD (Real.sqrt_nonneg _) he
  intro y hy
  rw [sqrtV_test hL (Rat.cast_nonneg.mpr hy)]
  simp only [decide_eq_true_eq]
  rw [← Rat.cast_le (K := ℝ)]
  unfold d₀
  push_cast
  norm_num

/-- Computable interval using only integer and rational operations and calls
to the exact rational statistic. L is N+1, the constant moment included. -/
def rationalInterval (L : ℕ) (U : ℚ → ℚ) : ℚ × ℚ :=
  let D := 10000*L
  let lo := (approxK D (4/9)).1
  let hi := (approxK D (4/11)).2
  if shortOrder L then (lo, hi)
  else
    let p := trials L U
    (max lo ((approxK D p.1).1 * (approxFactor D L).1),
      min hi ((approxK D p.2).2 + (5/6)*(approxV D L).2 + 0.61*(approxSqrtV D L).2))

private theorem lower_error {D L : ℕ} (hD : 1/(D:ℝ) ≤ 0.0001)
    {A : ℝ} (hA : a ≤ A) (hB : A ≤ b) (hz : z L < 0.059)
    {p r : ℚ × ℚ} (hp : Encloses D p A) (hr : Encloses D r (factor L)) :
    ((p.1:ℝ)*r.1 ≤ A*factor L) ∧ A*factor L - p.1*r.1 ≤ 3*(1/D:ℝ) := by
  have ha : 0 ≤ (p.1:ℝ) := by linarith only [hA, a_lower,hp.gap,hp.upper,hD]
  have hb : (p.1:ℝ) ≤ 1 := by linarith only [hp.lower,hB,b_upper]
  have hc : 0 ≤ (r.1:ℝ) := by linarith only [hr.gap,hr.upper,hD,factor_lower hz]
  have hd : 0 ≤ A := ha.trans hp.lower
  refine ⟨mul_le_mul hp.lower hr.lower hc hd, ?_⟩
  have h1 := mul_le_of_le_one_left (sub_nonneg.mpr hr.lower) hb
  have h2 := mul_le_of_le_one_right (sub_nonneg.mpr hp.lower) (factor_le L)
  linarith only [h1,h2,hp.gap,hp.upper,hr.gap,hr.upper,show (0:ℝ) ≤ 1/D by positivity]

private theorem upper_error {D L : ℕ} {B : ℝ} {p v r : ℚ × ℚ}
    (hp : Encloses D p B) (hv : Encloses D v (V L)) (hr : Encloses D r (Real.sqrt (V L))) :
    B+loss L ≤ (p.2:ℝ) + 5/6*v.2 + 0.61*r.2 ∧
    (p.2:ℝ) + 5/6*v.2 + 0.61*r.2 - (B+loss L) ≤ 3*(1/D:ℝ) := by
  unfold loss
  constructor
  · linarith only [hp.upper,hv.upper,hr.upper]
  · linarith only [hp.gap,hv.gap,hr.gap,hp.lower,hv.lower,hr.lower,
      show (0:ℝ) ≤ 1/D by positivity]

private theorem max_error {x y u v e : ℝ} (hx : x ≤ u) (hy : y ≤ v)
    (hu : u-x ≤ e) (hv : v-y ≤ e) :
    max x y ≤ max u v ∧ max u v - max x y ≤ e := by
  refine ⟨max_le_max hx hy, sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
  · linarith only [hu, le_max_left x y]
  · linarith only [hv, le_max_right x y]

private theorem min_error {x y u v e : ℝ} (hx : x ≤ u) (hy : y ≤ v)
    (hu : u-x ≤ e) (hv : v-y ≤ e) :
    min x y ≤ min u v ∧ min u v - min x y ≤ e := by
  refine ⟨min_le_min hx hy, sub_le_comm.mp (le_min ?_ ?_)⟩
  · linarith only [hu, min_le_left u v]
  · linarith only [hv, min_le_right u v]

theorem rationalInterval_spec {L : ℕ} (hL : 0 < L) (U : ℚ → ℚ) :
    let I := interval L U
    let J := rationalInterval L U
    ((J.1:ℝ) ≤ I.1 ∧ I.1 - J.1 ≤ 0.0005 * z L) ∧
    (I.2 ≤ (J.2:ℝ) ∧ J.2 - I.2 ≤ 0.0005 * z L) := by
  let D := 10000*L
  have hp : (0:ℝ) < L := by positivity
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < D := by unfold D; positivity
  have hD : 1/(D:ℝ) ≤ 0.0001 := by
    unfold D
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl]
  have hE : 3*(1/(D:ℝ)) ≤ 0.0005 * z L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_le_z hL) (by norm_num))
    unfold D
    push_cast
    field_simp
    norm_num
  have ha : Encloses D (approxK D (4/9)) a := approxK_spec hd ⟨by norm_num,le_rfl⟩
  have hb : Encloses D (approxK D (4/11)) b := approxK_spec hd ⟨le_rfl,by norm_num⟩
  have hal : a - (approxK D (4/9)).1 ≤ 0.0005 * z L := by
    linarith only [ha.gap,ha.upper,hE,z_pos hL]
  have hbu : ((approxK D (4/11)).2:ℝ) - b ≤ 0.0005 * z L := by
    linarith only [hb.gap,hb.lower,hE,z_pos hL]
  by_cases hs : shortOrder L
  · simp only [rationalInterval,interval,if_pos hs]
    exact ⟨⟨ha.lower,hal⟩,hb.upper,hbu⟩
  have hz := lt_of_not_ge (mt (shortOrder_iff hL).mpr hs)
  obtain ⟨hla,hm,hua,_⟩ := trial_geometry hL U
  obtain ⟨hl',hm',hu',_⟩ := trials_spec L U
  have hlo := lower_error hD hla (hm.trans hua) hz
    (approxK_spec hd ⟨hl'.trans hm',hu'⟩) (approxFactor_spec hd hL hz)
  have hhi := upper_error (approxK_spec hd ⟨hl',hm'.trans hu'⟩)
    (approxV_spec hd hL hz) (approxSqrtV_spec hd hL hz)
  simp only [rationalInterval,interval,if_neg hs]
  push_cast
  exact ⟨max_error ha.lower hlo.1 hal (hlo.2.trans hE), min_error hb.upper hhi.1 hbu (hhi.2.trans hE)⟩

theorem rational_interval {L : ℕ} (hL : 0 < L) {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (H : Inputs L U c M X) :
    let I := rationalInterval L U
    c ∈ Set.Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  obtain ⟨⟨hl,hl'⟩,hu,hu'⟩ := rationalInterval_spec hL U
  have hc := interval_contains hL H
  exact ⟨⟨hl.trans hc.1,hc.2.trans hu⟩,rounded_width hL U hl' hu'⟩

open MeasureTheory Real

/-- Rational enclosure via fully rational bisection, from explicit Fourier and side-specific inputs.
In particular the subcritical comparison here uses the exact sine expression. -/
theorem rational_from_fourier {μ : Measure Momentum} {L : ℕ} (hL : 2 ≤ L)
    {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (hstart : c ∈ Set.Icc a b)
    (hdct : ∀ t ∈ Set.Icc a b, c < t → 0 ≤ M t ∧ 1 - (c/t)^2 ≤ M t ^ 2)
    (hordered : ∀ y ∈ Set.Icc (4/11) (4/9), c < K y → M (K y) ≤ (U y : ℝ))
    (hf : SubcriticalInput μ c X)
    (hsub : ∀ y ∈ Set.Icc (4/11) (4/9), K y < c →
      (U y : ℝ) ≤ ((7/(6*L)) / sin (min ((L:ℝ) * arcsin (7/(6*L))) (π/2))^2)*X (K y)) :
    let I := rationalInterval L U
    c ∈ Set.Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  apply rational_interval (M := M) (X := X) (by omega)
  refine ⟨hstart, hdct, hordered, hf.reduce, ?_⟩
  intro y hy hc
  have hA : a ≤ K y := K_anti hy.1 hy.2
  have hx := hf.positive _ (show 1/5 ≤ K y by linarith [a_lower]) hc
  exact (hsub y hy hc).trans (mul_le_mul_of_nonneg_right
    (sine_cost (show (2:ℝ) ≤ L by exact_mod_cast hL)).le hx.le)

end FieldInterval
