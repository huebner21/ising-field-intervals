import Field.Minimax
import Lottes.Optimality

/-! # The common extremal construction

Substitution converts the scalar quotient bound to a polynomial majorant.
The reverse implication includes strict contractivity. The threshold
comparison then supplies uniqueness without using the multigrid uniqueness
theorem. The two independent papers need not import each other.
-/
noncomputable section
namespace Bridge
open Polynomial Set Real FieldInterval

variable {k : ℕ} {u x : ℝ} {p q : ℝ[X]}

/-- The sign convention uses a monic divisor. -/
def transform (u : ℝ) (p : ℝ[X]) :=
  C u * ((X * p.comp (1-X) ^ 2 - 1) /ₘ (X - C 1))

theorem cancel (hp : p.eval 0 = 1) :
    (1-X) * transform u p = C u * (1 - X * p.comp (1-X) ^ 2) := by
  have H : (X - C 1) * ((X * p.comp (1-X) ^ 2 - 1) /ₘ (X - C 1)) =
      X * p.comp (1-X) ^ 2 - 1 :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot, eval_comp, hp])
  unfold transform
  rw [map_one] at H ⊢
  linear_combination -(C u) * H

theorem transform_eval (hp : p.eval 0 = 1) (u x : ℝ) :
    (1-x) * (transform u p).eval x = u * (1 - x * p.eval (1-x)^2) := by
  have H := congrArg (fun P : ℝ[X] => P.eval x) (cancel (u := u) hp)
  simpa only [eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,eval_comp] using H

theorem transform_degree (hp : p.natDegree ≤ k) :
    (transform u p).natDegree < 2*k+1 := by
  have hd : (1-X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have he : (p.comp (1-X)).natDegree ≤ k := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hp hd).trans (by simp)
  have hz : (X * p.comp (1-X)^2 - 1).natDegree ≤ 1 + 2*k := by
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by simp)
    apply natDegree_mul_le.trans
    rw [natDegree_X,natDegree_pow]
    omega
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  rw [natDegree_divByMonic _ (monic_X_sub_C 1),natDegree_X_sub_C]; omega

/-- Cancellation did not lose the original polynomial or its sign. -/
theorem transform_injective (hu : 0 < u) (hp : p.eval 0 = 1) (hq : q.eval 0 = 1)
    (he : transform u p = transform u q) : p = q := by
  have H := (cancel (u := u) hp).symm.trans ((congrArg (fun z => (1-X)*z) he).trans (cancel hq))
  have hs := mul_left_cancel₀ (X_ne_zero (R := ℝ))
    (sub_right_injective (mul_left_cancel₀ (C_ne_zero.mpr hu.ne') H))
  have ht := congrArg (fun P : ℝ[X] => P.comp (1-X)) hs
  have hsub : ((1-X : ℝ[X]).comp (1-X)) = X := by simp [sub_comp]
  simp only [pow_comp,comp_assoc,hsub,comp_X] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
  · exact h
  · rw [h, eval_neg, hq] at hp
    norm_num at hp

def loss (u : ℝ) (p : ℝ[X]) (t : ℝ) :=
  (u^2 + (1-u^2)*t) * p.eval t ^ 2

def gap (u : ℝ) (P : ℝ[X]) (x : ℝ) := (1-(1-u^2)*x) * P.eval x - u

theorem gap_identity (hp : p.eval 0 = 1) (u x : ℝ) :
    (1-x)*gap u (transform u p) x = u*x*(u^2 - loss u p (1-x)) := by
  unfold gap loss
  linear_combination (1-(1-u^2)*x) * (transform_eval hp u x)

theorem gap_iff (hp : p.eval 0 = 1) (hu : 0 < u) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ gap u (transform u p) x ↔ loss u p (1-x) ≤ u^2 := by
  have he := gap_identity hp u x
  have h1 := sub_pos.mpr hx.2
  have h2 := mul_pos hu hx.1
  constructor
  · intro h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((mul_nonneg h1.le h).trans_eq he) h2)
  · intro h
    exact nonneg_of_mul_nonneg_right (he.trans_ge (mul_nonneg h2.le (sub_nonneg.mpr h))) h1

theorem comparison_iff (hd : p.natDegree ≤ k) (hp : p.eval 0 = 1)
    (hu : 0 < u) (hu' : u < 1) :
    CostBound (2*k+1) u u (transform u p) ↔
      ∀ t ∈ Icc (0:ℝ) 1, loss u p t ≤ u^2 := by
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      R u x ≤ (transform u p).eval x ↔ 0 ≤ gap u (transform u p) x := by
    rw [R,div_le_iff₀ (denom_pos hu hu'.le hx.2),gap,sub_nonneg,mul_comm]
  constructor
  · intro h
    have hc : Continuous (loss u p) := by
      have hcp : Continuous (fun x => p.eval x) := p.differentiable.continuous
      exact (continuous_const.add (continuous_const.mul continuous_id)).mul (hcp.pow _)
    have hI (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : loss u p t ≤ u^2 := by
      have hx : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have hx' := Ioo_subset_Icc_self hx
      have H := (gap_iff hp hu hx).mp ((he _ hx').mp (h.2 _ hx').1)
      simpa using H
    intro t ht
    exact le_on_closure hI hc.continuousOn continuousOn_const
      (by rw [closure_Ioo zero_ne_one]; exact ht)
  · intro h
    refine ⟨transform_degree hd,?_⟩
    intro x hx
    constructor
    · apply (he _ hx).mpr
      have hc : Continuous (gap u (transform u p)) := by
        have hcp : Continuous (fun x => (transform u p).eval x) :=
          (transform u p).differentiable.continuous
        exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul hcp).sub
          continuous_const
      have hI (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) : 0 ≤ gap u (transform u p) y :=
        (gap_iff hp hu hy).mpr (h _ ⟨by linarith [hy.2],by linarith [hy.1]⟩)
      exact le_on_closure hI continuousOn_const hc.continuousOn
        (by rw [closure_Ioo zero_ne_one]; exact hx)
    · rw [transform_eval hp]
      exact mul_le_of_le_one_right hu.le
        (sub_le_self _ (mul_nonneg hx.1 (sq_nonneg _)))

theorem quotient_iff (hd : p.natDegree ≤ k) (hp : p.eval 0 = 1)
    (hu : 0 < u) (hu' : u < 1) :
    CostBound (2*k+1) u u (transform u p) ↔
      Lottes.admissible k p ∧ ∀ t ∈ Ioc (0:ℝ) 1, Lottes.quotient p t ≤ u^2/(1-u^2) := by
  rw [comparison_iff hd hp hu hu']
  have hs : 0 < 1-u^2 := by nlinarith
  have he (ha : Lottes.admissible k p) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      Lottes.quotient p t ≤ u^2/(1-u^2) ↔ loss u p t ≤ u^2 := by
    rw [Lottes.quotient,div_le_div_iff₀ (Lottes.den_pos ha ht) hs,loss]
    constructor <;> intro H <;> linarith
  constructor
  · intro h
    have ha : Lottes.admissible k p := by
      refine ⟨hd,hp,?_⟩
      intro t ht
      have hh := h t (Ioc_subset_Icc_self ht)
      unfold loss at hh
      have ht' := mul_pos hs ht.1
      have hn : p.eval t ^ 2 < 1 := by
        apply lt_of_mul_lt_mul_left _ (show 0 ≤ u^2+(1-u^2)*t by positivity)
        linarith
      exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    exact ⟨ha,fun t ht => (he ha t ht).mpr (h t (Ioc_subset_Icc_self ht))⟩
  · rintro ⟨ha,hb⟩ t ht
    rcases ht.1.eq_or_lt with he'|ht'
    · simp [← he',loss,hp]
    · exact (he ha t ⟨ht',ht.2⟩).mp (hb _ ⟨ht',ht.2⟩)

theorem threshold_eq (k : ℕ) : threshold (2*k+1) = Lottes.w k := by
  unfold threshold Lottes.w Lottes.theta; push_cast; rfl

theorem optimizer_bound (hk : 1 ≤ k) :
    CostBound (2*k+1) (Lottes.w k) (Lottes.w k)
      (transform (Lottes.w k) (Lottes.optimizer k)) := by
  have hu : Lottes.w k < 1 := (threshold_eq k).symm.trans_lt
    (threshold_data (show 2 ≤ 2*k+1 by omega)).2.1
  apply (comparison_iff (Lottes.optimizer_degree hk) (Lottes.optimizer_zero hk)
    (Lottes.w_pos hk) hu).mpr
  exact fun _ hx => Lottes.optimizer_bound hk hx

theorem transform_optimizer (hk : 1 ≤ k) :
    transform (Lottes.w k) (Lottes.optimizer k) =
    Kernel.majorant (2*k+1) (Lottes.w k) := by
  have hL : 2 ≤ 2*k+1 := by omega
  have hh := threshold_data hL
  rw [threshold_eq] at hh
  exact Kernel.threshold_unique hL hh.1 hh.2.1 hh.2.2 _ (optimizer_bound hk).1
    (optimizer_bound hk).2

/-- The companion majorant's uniqueness forces the optimizer. -/
theorem unique (hk : 1 ≤ k) (ha : Lottes.admissible k p)
    (hq : ∀ t ∈ Ioc (0:ℝ) 1, Lottes.quotient p t ≤ Lottes.w k ^ 2 / Lottes.s k) :
    p = Lottes.optimizer k := by
  have hL : 2 ≤ 2*k+1 := by omega
  have hh := threshold_data hL
  rw [threshold_eq] at hh
  have hc := (quotient_iff ha.1 ha.2.1 hh.1 hh.2.1).mpr ⟨ha,hq⟩
  apply transform_injective hh.1 ha.2.1 (Lottes.optimizer_zero hk)
  rw [transform_optimizer hk]
  exact Kernel.threshold_unique hL hh.1 hh.2.1 hh.2.2 _ hc.1 hc.2

end Bridge
