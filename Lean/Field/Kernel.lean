import Field.KernelAngles

/-! # Alternation for the constrained majorant below threshold

The polynomial and its degree bound are in KernelPolynomial. Theorem
feasible in KernelFeasible gives both constraints, including the threshold.
-/
noncomputable section
namespace FieldInterval.Kernel
open Polynomial Real
variable {L : ℕ} {w : ℝ}

/-- The contact points decrease from one to zero, alternating between
equality with the kernel and equality with the cost envelope. -/
theorem alternation (hL : 2 ≤ L) (hw : 0 < w) (hu : w < 1)
    (ha : (L:ℝ) * Real.arcsin w < π/2) :
    ∃ f : Fin (L+1) → ℝ, StrictAnti f ∧ (∀ i, f i ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i, Even i.val → (majorant L w).eval (f i) = w / (1 - (1-w^2)*f i)) ∧
      (∀ i, Odd i.val → (1-f i)*(majorant L w).eval (f i) = cost L w) ∧
      f 0 = 1 ∧ f (Fin.last L) = 0 := by
  have h : Valid L w := ⟨hL, hw, hu, ha.le⟩
  choose r hr using h.angle_exists ha
  have h0 : r 0 = arcsin w := (hr 0).2.2.2.1 rfl
  have hL' : r (Fin.last L) = π/2 := (hr _).2.2.2.2 rfl
  have hm : StrictMono r := by
    intro i j hij
    exact (hr i).2.2.1.trans_le (((grid_strict hL).monotone
      (show i.val+1 ≤ j.val from hij)).trans (hr j).2.1)
  have hi (i : Fin (L+1)) : r i ∈ Set.Icc (0:ℝ) (π/2) :=
    ⟨(grid_nonneg L i.val).trans (hr i).2.1, (hm.monotone (Fin.le_last i)).trans_eq hL'⟩
  let f (i : Fin (L+1)) := point w (r i)
  have hf : StrictAnti f := fun i j hij => h.point_strict (hi i) (hi j) (hm hij)
  have hf0 : f 0 = 1 := by rw [show f 0 = point w (r 0) from rfl, h0, h.point_at]
  have hfl : f (Fin.last L) = 0 := by simp [f, hL', point]
  have hfI (i) : f i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hfl.symm.trans_le (hf.antitone (Fin.le_last i)),
      (hf.antitone (Fin.zero_le i)).trans_eq hf0⟩
  refine ⟨f, hf, hfI, ?_, ?_, hf0, hfl⟩
  · intro i he
    exact h.lower_eq (hfI i).2 (h.v_point (r i)) (even_contact he (hr i).1)
  · intro i ho
    exact h.upper_eq (hfI i).2 (h.v_point (r i)) (odd_contact ho (hr i).1)

end FieldInterval.Kernel
