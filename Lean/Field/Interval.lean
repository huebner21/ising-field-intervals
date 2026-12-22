import Field.Width
import Field.Susceptibility

/-! Cubic critical interval. `cubic_interval` specifies the Ising inputs
explicitly. The arithmetic and decision steps use no regularity or
monotonicity assumption on the rational statistic U. -/

namespace FieldInterval
noncomputable section

open Real

/-- On the ordered side, the Duminil-Copin–Tassion estimate and a
magnetization upper bound put the critical point above the lower trial. -/
theorem ordered_trial {L : ℕ} {t c m u : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (hdct : 1 - (c/t)^2 ≤ m^2)
    (hmu : m ≤ u) (hu : u ≤ q L) : t * factor L ≤ c := by
  rw [mul_comm, ← le_div_iff₀ ht]
  apply Real.sqrt_le_iff.mpr
  have hs := pow_le_pow_left₀ hm (hmu.trans hu) 2
  exact ⟨div_nonneg hc ht.le, by linarith⟩

/-- On the subcritical side, the moment comparison forces the inverse
susceptibility to be at most V. -/
theorem inverse_trial {L : ℕ} (hL : 0 < L) {u x : ℝ} (hx : 0 < x)
    (hu : q L ≤ u) (hcomp : u ≤ (1.3801/L)*x) : x⁻¹ ≤ V L := by
  have hl : (0 : ℝ) < L := by positivity
  have hm := mul_le_mul_of_nonneg_left (hu.trans hcomp) hl.le
  have h : (L:ℝ)*q L ≤ 1.3801*x := by
    refine hm.trans ?_
    field_simp
    exact le_rfl
  rw [← one_div, div_le_iff₀ hx]
  have hv := mul_le_mul_of_nonneg_right h (V_pos hL).le
  linarith only [hv, V_mul hL]

theorem subcritical_trial {L : ℕ} (hL : 0 < L) {t c u : ℝ} {X : ℝ → ℝ}
    (ht : 1/5 ≤ t) (hct : t < c) (hs : Susceptibility c X)
    (hu : q L ≤ u) (hcomp : u ≤ (1.3801/L)*X t) : c ≤ t + loss L := by
  have h := inverse_trial hL (hs.positive t ht hct) hu hcomp
  have hl := hs.relaxed ht hct
  unfold loss
  linarith only [h, Real.sqrt_le_sqrt h, hl]

/-- Side-specific inputs. No moment information is needed at criticality.
The variable y denotes the rational activity exp(-4K). -/
structure Inputs (L : ℕ) (U : ℚ → ℚ) (c : ℝ) (M X : ℝ → ℝ) : Prop where
  start : c ∈ Set.Icc a b
  dct : ∀ t ∈ Set.Icc a b, c < t → 0 ≤ M t ∧ 1 - (c/t)^2 ≤ M t ^ 2
  ordered : ∀ y ∈ Set.Icc (4/11) (4/9), c < K y → M (K y) ≤ (U y : ℝ)
  susceptibility : Susceptibility c X
  subcritical : ∀ y ∈ Set.Icc (4/11) (4/9), K y < c → (U y : ℝ) ≤ (1.3801/L)*X (K y)

/-- Conditional containment at every order, including both endpoint exceptions. -/
theorem interval_contains {L : ℕ} (hL : 0 < L) {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (H : Inputs L U c M X) : c ∈ Set.Icc (interval L U).1 (interval L U).2 := by
  by_cases hs : shortOrder L
  · simpa only [interval, if_pos hs] using H.start
  obtain ⟨hl, hm, hu, hx, hy, _⟩ := trial_geometry hL U
  obtain ⟨hl', hm', hu', _⟩ := trials_spec L U
  have ha := H.start.1
  have hb := H.start.2
  have ht : 0 < K (trials L U).1 := by linarith only [hl,a_lower]
  have hc : 0 ≤ c := by linarith only [ha,a_lower]
  have hka : K (trials L U).1 ∈ Set.Icc a b := ⟨hl, hm.trans hu⟩
  have hkb : K (trials L U).2 ∈ Set.Icc a b := ⟨hl.trans hm, hu⟩
  simp only [interval, if_neg hs, Set.mem_Icc, max_le_iff, le_min_iff]
  refine ⟨⟨ha, ?_⟩, hb, ?_⟩
  · by_cases h : c < K (trials L U).1
    · obtain ⟨hn,hd⟩ := H.dct _ hka h
      exact ordered_trial ht hc hn hd (H.ordered _ ⟨hl'.trans hm', hu'⟩ h) (hx.resolve_left (by linarith))
    · exact (mul_le_of_le_one_right ht.le (factor_le L)).trans (le_of_not_gt h)
  · by_cases h : K (trials L U).2 < c
    · have h₀ : 1/5 ≤ K (trials L U).2 := by linarith only [a_lower,hkb.1]
      exact subcritical_trial hL h₀ h H.susceptibility (hy.resolve_left (by linarith))
        (H.subcritical _ ⟨hl', hm'.trans hu'⟩ h)
    · exact (le_of_not_gt h).trans (le_add_of_nonneg_right (loss_nonneg hL))

/-- The paper's cubic estimate with the literal exponent and constant. -/
theorem cubic_interval {N : ℕ} (hN : 1 ≤ N) {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (H : Inputs (N+1) U c M X) :
    let I := interval (N+1) U
    c ∈ Set.Icc I.1 I.2 ∧ I.2 - I.1 < (9/10) * ((N:ℝ)+1) ^ (-2/5 : ℝ) := by
  have hL : 0 < N+1 := lt_of_lt_of_le hN (Nat.le_succ N)
  refine ⟨interval_contains hL H, ?_⟩
  have h := interval_width hL U
  have hp := z_pos hL
  unfold z at h hp
  push_cast at h hp
  linarith only [h,hp]

end
end FieldInterval
