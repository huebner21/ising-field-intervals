import Field.Interval

/-! Exact grid enclosures for the cubic endpoints. These specify rational
outputs by floor and ceiling, separately from any numerical implementation. -/

namespace FieldInterval
noncomputable section

def denominator (L : ℕ) : ℕ := 10000*L

def grid (L : ℕ) (U : ℚ → ℚ) : ℚ × ℚ :=
  let I := interval L U
  let D := denominator L
  ((⌊I.1 * D⌋ : ℚ) / D, (⌈I.2 * D⌉ : ℚ) / D)

theorem grid_spec {L : ℕ} (hL : 0 < L) (U : ℚ → ℚ) :
    let I := interval L U
    let J := grid L U
    (J.1:ℝ) ≤ I.1 ∧ I.2 ≤ (J.2:ℝ) ∧
      I.1 - J.1 ≤ 0.0005 * z L ∧ J.2 - I.2 ≤ 0.0005 * z L := by
  have hp : (0:ℝ) < denominator L := by unfold denominator; positivity
  have he : 1 / (denominator L:ℝ) ≤ 0.0005 * z L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_le_z hL) (by norm_num))
    unfold denominator
    push_cast
    field_simp
    norm_num
  have hs := (div_le_iff₀ hp).mp he
  simp only [grid]
  push_cast
  let x := (interval L U).1 * (denominator L:ℝ)
  let y := (interval L U).2 * (denominator L:ℝ)
  refine ⟨(div_le_iff₀ hp).mpr (Int.floor_le x), (le_div_iff₀ hp).mpr (Int.le_ceil y), ?_, ?_⟩
  · rw [sub_le_comm, le_div_iff₀ hp]
    have h := Int.lt_floor_add_one x
    unfold x at h
    linarith only [h, hs]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    have h := Int.ceil_lt_add_one y
    unfold y at h
    linarith only [h, hs]

theorem grid_interval {L : ℕ} (hL : 0 < L) {U : ℚ → ℚ} {c : ℝ} {M X : ℝ → ℝ}
    (H : Inputs L U c M X) :
    let I := grid L U
    c ∈ Set.Icc (I.1:ℝ) (I.2:ℝ) ∧ (I.2:ℝ) - I.1 < 0.9 * (L:ℝ) ^ (-2/5:ℝ) := by
  obtain ⟨hl,hu,hl',hu'⟩ := grid_spec hL U
  have hc := interval_contains hL H
  exact ⟨⟨hl.trans hc.1, hc.2.trans hu⟩, rounded_width hL U hl' hu'⟩

end
end FieldInterval
