import Field.Matched
/-! Necessity in Theorem 3. Scale *all* nodes by t < 1 and recompute
the masses, which keeps the two lists of moments identical. No continuity
of the statistical rule is assumed or used. -/
noncomputable section
namespace FieldInterval
open Polynomial Finset Filter Topology Alternation Real
variable {L : ℕ} {x : Fin (L+1) → ℝ} {w c : ℝ} {S : (Fin L → ℝ) → ℝ}

theorem gap_limit (hx : StrictAnti x) (hm : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hw : 0 < w) (hu : w ≤ 1) :
    Tendsto (fun t : ℝ => gap w c (fun i => t*x i)) (𝓝[<] 1) (𝓝 (gap w c x)) := by
  have ht (i : Fin (L+1)) : Tendsto (fun t : ℝ => t*x i) (𝓝[<] 1) (𝓝 (x i)) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.mul_const (x i)
  have hd (i : Fin (L+1)) :
      Tendsto (fun t : ℝ => denom (fun j => t*x j) i) (𝓝[<] 1) (𝓝 (denom x i)) := by
    unfold denom
    exact tendsto_finset_prod _ (fun j _ => (ht i).sub (ht j))
  unfold gap
  apply tendsto_finset_sum
  intro i _
  by_cases he : Even i.val
  · simp only [if_pos he, R]
    exact (tendsto_const_nhds.div (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (ht i))) (denom_pos hw hu (hm i).2).ne').div (hd i) (denom_ne hx i)
  · simp only [if_neg he]
    have hi : i ≠ 0 := by intro h; apply he; simp [h]
    have hp : x i < 1 := (hx (Fin.pos_of_ne_zero hi)).trans_le (hm 0).2
    exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (ht i)).inv₀
      (sub_pos.mpr hp).ne')).div (hd i) (denom_ne hx i)

theorem gap_at_limit (hL : 2 ≤ L) (hx : StrictAnti x) (hm : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hw : 0 < w) (hu : w ≤ 1) (h : OnAtoms L w c S) : gap w c x ≤ 0 := by
  apply le_of_tendsto (gap_limit hx hm hw hu)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
  apply gap_nonpos hL _ _ h
  · intro i j hij
    exact mul_lt_mul_of_pos_left (hx hij) ht.1
  · intro i
    exact ⟨mul_nonneg ht.1.le (hm i).1,
      (mul_le_of_le_one_right ht.1.le (hm i).2).trans_lt ht.2⟩

theorem onAtoms_zero (h : OnAtoms L w c S) : w ≤ c := by
  let a : Fin (L+1) → ℝ := fun i => if i = 0 then 1 else 0
  have hh := h (fun _ => 0) a (by simp) (by intro i; unfold a; split <;> norm_num) (by simp [a])
  simpa [R, a] using hh.1.trans hh.2

theorem onAtoms_small (hL : 2 ≤ L) (hw : 0 < w) (hu : w < 1)
    (ha : (L : ℝ) * arcsin w < π/2) (h : OnAtoms L w c S) : Kernel.cost L w ≤ c := by
  obtain ⟨x,hx,hm,he,ho,_,_⟩ := Kernel.alternation hL hw hu ha
  have hg := gap_at_limit hL hx hm hw hu.le h
  rw [gap_split, sub_nonpos] at hg
  have heq : ∑ i, leftMass x i * R w (x i) =
      Kernel.cost L w * ∑ i, rightMass x i * (1 - x i)⁻¹ := by
    calc
      _ = ∑ i, leftMass x i * (Kernel.majorant L w).eval (x i) := by
        apply sum_congr rfl
        intro i _
        unfold leftMass
        split
        next hi => rw [he i hi]; rfl
        next => simp
      _ = ∑ i, rightMass x i * (Kernel.majorant L w).eval (x i) :=
        match_poly hx (Kernel.majorant_degree hL w)
      _ = _ := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        unfold rightMass
        split
        next => simp
        next hi =>
          have hi0 : i ≠ 0 := by intro hh; apply hi; simp [hh]
          have hp : 0 < 1 - x i := sub_pos.mpr
            ((hx (Fin.pos_of_ne_zero hi0)).trans_le (hm 0).2)
          rw [← ho i (Nat.not_even_iff_odd.mp hi)]
          field_simp
  have hpos : 0 < ∑ i, rightMass x i * (1 - x i)⁻¹ := by
    apply lt_of_lt_of_le (right_total_pos hL hx)
    apply sum_le_sum
    intro i _
    by_cases h0 : i = 0
    · simp [rightMass, h0]
    · have hp : 0 < 1 - x i := sub_pos.mpr ((hx (Fin.pos_of_ne_zero h0)).trans_le (hm 0).2)
      exact le_mul_of_one_le_right (rightMass_nn hx i)
        ((one_le_inv₀ hp).mpr (sub_le_self 1 (hm i).1))
  rw [heq] at hg
  exact le_of_mul_le_mul_right hg hpos

end FieldInterval
