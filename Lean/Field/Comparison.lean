import Field.Kernel
import Alternation

/-! Sharp polynomial comparison below the threshold. -/
noncomputable section
namespace FieldInterval
open Polynomial Real
variable {L : ℕ} {w c : ℝ}

def R (w x : ℝ) := w / (1 - (1 - w^2)*x)

def CostBound (L : ℕ) (w c : ℝ) (P : ℝ[X]) : Prop :=
  P.natDegree < L ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, R w x ≤ P.eval x ∧ (1-x)*P.eval x ≤ c

theorem denom_pos (hw : 0 < w) (hu : w ≤ 1) {x : ℝ} (hx : x ≤ 1) :
    0 < 1 - (1-w^2)*x := by
  have hh : 0 ≤ 1-w^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hx hh]

theorem cost_at_zero {p : ℝ[X]} (h : CostBound L w c p) : w ≤ c := by
  have hh := h.2 0 ⟨le_rfl, zero_le_one⟩
  simp [R] at hh
  exact hh.1.trans hh.2

theorem unique_small (hL : 2 ≤ L) (hw : 0 < w) (hu : w < 1)
    (ha : (L:ℝ) * arcsin w < π/2) {Q : ℝ[X]}
    (hq : CostBound L w c Q) (hc : c ≤ Kernel.cost L w) : Q = Kernel.majorant L w := by
  obtain ⟨x,hx,hm,he,ho,_,_⟩ := Kernel.alternation hL hw hu ha
  have hC := (Kernel.Valid.mk hL hw hu ha.le).cost_pos
  symm
  apply sub_eq_zero.mp
  apply Alternation.unique hx
  · exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (Kernel.majorant_degree hL _) hq.1)
  · intro i
    rw [eval_sub]
    rcases Nat.even_or_odd i.val with hi | hi
    · rw [hi.neg_one_pow, one_mul, he i hi]
      exact sub_nonpos.mpr (hq.2 _ (hm i)).1
    · rw [hi.neg_one_pow, neg_one_mul, neg_sub]
      have hxi : 0 < 1 - x i := by
        have hne : 1 - x i ≠ 0 := left_ne_zero_of_mul (show
          (1 - x i) * (Kernel.majorant L w).eval (x i) ≠ 0 by rw [ho i hi]; exact hC.ne')
        exact (sub_nonneg.mpr (hm i).2).lt_of_ne (Ne.symm hne)
      apply sub_nonpos.mpr
      exact le_of_mul_le_mul_left (((hq.2 _ (hm i)).2.trans hc).trans_eq (ho i hi).symm) hxi

theorem least_small (hL : 2 ≤ L) (hw : 0 < w) (hu : w < 1)
    (ha : (L:ℝ) * arcsin w < π/2) :
    IsLeast {c | ∃ P, CostBound L w c P} (Kernel.cost L w) := by
  refine ⟨⟨Kernel.majorant L w, Kernel.feasible hL hw hu ha.le⟩, ?_⟩
  rintro c ⟨Q,hq⟩
  by_contra! h
  have hq' := unique_small hL hw hu ha hq h.le
  subst Q
  obtain ⟨x, _, hm, _, ho, _, _⟩ := Kernel.alternation hL hw hu ha
  let i : Fin (L+1) := ⟨1,by omega⟩
  exact h.not_ge ((ho i (by exact odd_one)).symm.trans_le (hq.2 _ (hm i)).2)

end FieldInterval
