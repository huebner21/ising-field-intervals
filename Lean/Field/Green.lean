import Field.Walk
import Field.Gaussian
import Field.Start

/-! The Green estimate assuming the standard closed-walk expansion and
its Gaussian domination. The finite sum and tail comparison are proved here. -/

namespace FieldInterval.Walk
noncomputable section

open Real MeasureTheory

def returnProb (n : ℕ) : ℝ := ((n.centralBinom:ℝ) * row n) / (36:ℝ)^n

theorem finite_sum (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), returnProb i / 6) =
      (numerator (n+1):ℝ) / (6*36^n) := by
  induction n with
  | zero => simp [returnProb, numerator]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show numerator (n+1+1) = 36*numerator (n+1) + (n+1).centralBinom*row (n+1) by rfl, returnProb]
    push_cast
    rw [pow_succ]
    field_simp

private theorem partial_from_integer {n : ℕ}
    (h : numerator (n+1) * 10^10 < 2502728337 * 6 * 36^n) :
    (∑ i ∈ Finset.range (n+1), returnProb i / 6) < 0.2502728337 := by
  rw [finite_sum, div_lt_iff₀ (by positivity)]
  have he := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast at he
  linarith only [he]

theorem partial_bound :
    (∑ i ∈ Finset.range (1000+1), returnProb i / 6) < 0.2502728337 :=
  partial_from_integer (n := 1000) integer_bound

theorem tail_step {t : ℝ} (ht : 0 < t) :
    0.238/((t+1)*√(t+1))/6 ≤ 0.238/(3*√t) - 0.238/(3*√(t+1)) := by
  have ha := Real.sq_sqrt ht.le
  have hb := Real.sq_sqrt (show 0 ≤ t+1 by positivity)
  have hc : √t * √(t+1) ≤ t+1 := by nlinarith [sq_nonneg (√t - √(t+1))]
  have hh : √t ≤ 2*(t+1)*(√(t+1) - √t) := by
    apply le_of_mul_le_mul_left _ (show 0 < √t + √(t+1) by positivity)
    have he : (√t + √(t+1))*(√(t+1) - √t) = 1 := by linarith only [ha,hb]
    linarith only [ha, hc, congrArg (fun r : ℝ => 2*(t+1)*r) he]
  field_simp
  linarith only [hh]

theorem finite_tail (hg : ∀ n : ℕ, 1000 ≤ n → returnProb n ≤ gaussian n) (m : ℕ) :
    (∑ i ∈ Finset.range (1001+m), returnProb i / 6) + 0.238/(3*√(1000+m : ℝ)) ≤
      (∑ i ∈ Finset.range (1000+1), returnProb i / 6) + 0.238/(3*√1000) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ]
    have hn : (1000:ℝ) ≤ ((1001+m : ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m)]
    have hh := (hg _ (show 1000 ≤ 1001+m by omega)).trans (gaussian_bound hn).le
    have hu := tail_step (t := 1000+m) (by positivity)
    push_cast at hh ⊢
    rw [show (1001:ℝ)+m = 1000+m+1 by ring] at hh
    rw [show (1000:ℝ)+(m+1) = 1000+m+1 by ring]
    linarith only [ih,hu,hh]

theorem green_bound {G : ℝ} (hwalk : HasSum (fun n => returnProb n / 6) G)
    (hg : ∀ n : ℕ, 1000 ≤ n → returnProb n ≤ gaussian n) :
    G < 0.2528 := by
  apply green_tail_arithmetic partial_bound.le
  apply le_of_tendsto hwalk.tendsto_sum_nat
  filter_upwards [Filter.eventually_ge_atTop (1001:ℕ)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact le_trans (le_add_of_nonneg_right (by positivity)) (finite_tail hg m)

theorem starting_interval {μ : Measure Momentum} {c : ℝ} {M X : ℝ → ℝ}
    (hc : 0 ≤ c)
    (hpath : ∀ t : ℝ, 0 < t → 5*tanh t < 1 →
      ∀ h : ℝ, 0 < h → M t ≤ h * (1 + 6*tanh t / (1-5*tanh t)))
    (hdct : ∀ t, c < t → 0 ≤ M t ∧ 1 - (c/t)^2 ≤ M t ^ 2)
    (H : SubcriticalInput μ c X)
    (hint : Integrable (fun k : Momentum => (dispersion k)⁻¹) μ)
    (hwalk : HasSum (fun n => returnProb n / 6) (∫ k, (dispersion k)⁻¹ ∂μ))
    (hg : ∀ n : ℕ, 1000 ≤ n → returnProb n ≤ gaussian n) : c ∈ Set.Icc a b :=
  ⟨start_lower hc hpath hdct, start_upper H hint (green_bound hwalk hg).le⟩

end
end FieldInterval.Walk
