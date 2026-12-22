import Field.LeeYangFinite
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Constructing the folded limiting law

FiniteData supplies the finite-volume root representation and the
thermodynamic limits. The finite row identity follows from Roots.series.
Compactness gives one subsequence for every field and every power at once.
-/
noncomputable section
namespace FieldInterval.LeeYang
open Real MeasureTheory Filter Set Topology

/-- At fixed coupling, a sequence of finite conjugate-root lists.
The first convergence hypothesis is at positive field. The second may
equivalently be supplied by eventual stabilization of each finite row. -/
structure FiniteData (m : ℝ → ℝ) (a : ℕ → ℝ) where
  roots : ℕ → Roots
  field : ∀ u ∈ Ioo (0:ℝ) 1, Tendsto (fun n => (roots n).mag u) atTop (𝓝 (m u))
  rows : ∀ j : ℕ, Tendsto (fun n => (roots n).row j) atTop (𝓝 (a j))

variable {m : ℝ → ℝ} {a : ℕ → ℝ}

def FiniteData.of_stabilization (p : ℕ → Roots)
    (hf : ∀ u ∈ Ioo (0:ℝ) 1, Tendsto (fun n => (p n).mag u) atTop (𝓝 (m u)))
    (hs : ∀ j : ℕ, ∀ᶠ n in atTop, (p n).row j = a j) : FiniteData m a :=
  ⟨p,hf,fun j => tendsto_const_nhds.congr' ((hs j).mono (fun _ hn => hn.symm))⟩

def push (ν : ProbabilityMeasure Segment) : Measure ℝ :=
  Measure.map (fun x : Segment => (x:ℝ)) (ν : Measure Segment)

theorem push_prob (ν : ProbabilityMeasure Segment) : IsProbabilityMeasure (push ν) := by
  constructor
  rw [push, Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  simp

theorem push_support (ν : ProbabilityMeasure Segment) :
    ∀ᵐ x ∂(push ν), x ∈ Icc (0:ℝ) 1 := by
  apply (ae_map_iff (μ := (ν : Measure Segment)) (p := fun x : ℝ => x ∈ Icc (0:ℝ) 1)
    measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
  exact Eventually.of_forall (fun x => x.property)

theorem limit_integral {ν : ProbabilityMeasure Segment} {p : ℕ → ProbabilityMeasure Segment}
    (ht : Tendsto p atTop (𝓝 ν)) (f : ℝ → ℝ) (hm : Measurable f)
    (hc : Continuous (fun x : Segment => f (x:ℝ))) :
    Tendsto (fun n => ∫ x, f x ∂(p n : Measure Segment)) atTop
      (𝓝 (∫ x, f x ∂(push ν))) := by
  rw [push, integral_map_of_stronglyMeasurable measurable_subtype_coe hm.stronglyMeasurable]
  let g : BoundedContinuousFunction Segment ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => f x,hc⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g

/-- Existence of a single probability measure on the real line giving
all strictly positive-field transforms and all the limiting coefficients. -/
theorem limiting_law (H : FiniteData m a) : ∃ μ, Law m a μ := by
  obtain ⟨ν,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n => (H.roots n).empirical)
  refine ⟨push ν,push_prob ν,push_support ν,?_,?_⟩
  · intro u hu
    have hc : Continuous (fun x : Segment => R u x) := by
      unfold R
      exact continuous_const.div (continuous_const.sub (continuous_const.mul
        continuous_subtype_val)) (fun x => (denom_pos hu.1 hu.2.le x.property.2).ne')
    have hm : Measurable (R u) := by unfold R; fun_prop
    have hl := limit_integral ht (R u) hm hc
    simp only [Function.comp_def, Roots.integral_field _ hu.1] at hl
    exact tendsto_nhds_unique ((H.field u hu).comp hφ.tendsto_atTop) hl
  · intro j
    have hl := limit_integral ht (fun x => x^j) (measurable_id.pow_const j)
      (continuous_subtype_val.pow j)
    simp only [Function.comp_def, Roots.integral_power] at hl
    exact tendsto_nhds_unique ((H.rows j).comp hφ.tendsto_atTop) hl

end FieldInterval.LeeYang
