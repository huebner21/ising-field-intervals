import Field.WalkMomentsProduct

/-! Spectral reflection by translating each momentum by π modulo 2π.
The two disjoint half-intervals exchange places and every cosine changes sign. -/

namespace FieldInterval.Walk
noncomputable section

open Real MeasureTheory Set

private def halfTurn (x : ℝ) : ℝ := if x ≤ 0 then x + π else x + (-π)

private theorem halfTurn_measurable : Measurable halfTurn :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_id.add measurable_const) (measurable_id.add measurable_const)

private theorem halfTurn_cos (x : ℝ) : cos (halfTurn x) = -cos x := by
  unfold halfTurn
  split
  · exact Real.cos_add_pi x
  · exact Real.cos_sub_pi x

private theorem translate_interval (a b c : ℝ) :
    Measure.map (fun x => x + c) (volume.restrict (Ioc a b)) =
      volume.restrict (Ioc (a+c) (b+c)) := by
  have hp := measurePreserving_add_right volume c
  have he : (fun x => x+c) ⁻¹' Ioc (a+c) (b+c) = Ioc a b := by
    ext x
    simp
  have hm := Measure.restrict_map (μ := volume) hp.measurable
    (measurableSet_Ioc (a := a+c) (b := b+c))
  rw [hp.map_eq,he] at hm
  exact hm.symm

private theorem halfTurn_preserving :
    MeasurePreserving halfTurn (volume.restrict (Icc (-π) π)) (volume.restrict (Icc (-π) π)) := by
  have left : Measure.map halfTurn (volume.restrict (Ioc (-π) 0)) = volume.restrict (Ioc 0 π) := by
    refine (Measure.map_congr (g := fun x => x+π) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact if_pos hx.2
    · simpa only [neg_add_cancel,zero_add] using translate_interval (-π) 0 π
  have right : Measure.map halfTurn (volume.restrict (Ioc 0 π)) = volume.restrict (Ioc (-π) 0) := by
    refine (Measure.map_congr (g := fun x => x+(-π)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact if_neg hx.1.not_ge
    · simpa only [add_neg_cancel,zero_add] using translate_interval 0 π (-π)
  have hd : Disjoint (Ioc (-π) 0) (Ioc 0 π) :=
    Set.disjoint_left.mpr fun _ hl hr => hr.1.not_ge hl.2
  refine ⟨halfTurn_measurable, ?_⟩
  rw [← restrict_Ioc_eq_restrict_Icc, ← Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr pi_pos.le)
    pi_pos.le, Measure.restrict_union hd measurableSet_Ioc,
    Measure.map_add _ _ halfTurn_measurable, left, right, add_comm]

private def turn (k : Momentum) : Momentum := fun i => halfTurn (k i)

private theorem turn_preserving : MeasurePreserving turn cubeLaw cubeLaw := by
  have h := measurePreserving_pi (fun _ : Fin 3 => volume.restrict (Icc (-π) π))
    (fun _ => volume.restrict (Icc (-π) π)) (f := fun _ => halfTurn)
    (fun _ => halfTurn_preserving)
  refine ⟨h.measurable, ?_⟩
  unfold cubeLaw normalizedVolume box
  rw [Measure.restrict_smul, Measure.map_smul]
  congr 1
  change Measure.map turn ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict _) =
    (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict _
  rw [Measure.restrict_pi_pi]
  exact h.map_eq

private theorem turn_wave (k : Momentum) : wave (turn k) = -wave k := by
  simp only [wave, dispersion, turn, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, halfTurn_cos]
  ring

theorem reflection (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ k, f (wave k) ∂cubeLaw) = ∫ k, f (-wave k) ∂cubeLaw := by
  have hc : Continuous (fun k => f (wave k)) := by unfold wave dispersion; fun_prop
  have h := integral_map turn_preserving.aemeasurable hc.aestronglyMeasurable
  simp only [turn_preserving.map_eq, turn_wave] at h
  exact h

end
end FieldInterval.Walk
