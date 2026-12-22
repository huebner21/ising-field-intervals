import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common finite alternation lemma for the two extremal problems. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace Alternation
variable {k : ℕ} {x : Fin (k+1) → ℝ}

def denom (x : Fin (k+1) → ℝ) (i : Fin (k+1)) : ℝ :=
  ∏ j ∈ univ.erase i, (x i - x j)

/-- In decreasing order exactly the first i factors are negative. -/
theorem signed_pos (h : StrictAnti x) (i : Fin (k+1)) :
    0 < (-1:ℝ)^i.val * denom x i := by
  have he : univ.erase i = Iio i ∪ Ioi i := by
    ext j
    simp
  have hd : Disjoint (Iio i) (Ioi i) :=
    disjoint_left.mpr fun _ hj hj' => (not_lt_of_ge (mem_Iio.mp hj).le) (mem_Ioi.mp hj')
  have hf : (∏ j ∈ Iio i, (x i - x j)) =
      (-1:ℝ)^i.val * ∏ j ∈ Iio i, (x j - x i) := by
    rw [← Fin.card_Iio i, ← prod_neg]
    apply prod_congr rfl
    intro j _
    ring
  have h1 : 0 < ∏ j ∈ Iio i, (x j - x i) :=
    prod_pos fun _ hj => sub_pos.mpr (h (mem_Iio.mp hj))
  have h2 : 0 < ∏ j ∈ Ioi i, (x i - x j) :=
    prod_pos fun _ hj => sub_pos.mpr (h (mem_Ioi.mp hj))
  unfold denom
  rw [he, prod_union hd, hf, ← mul_assoc, ← mul_assoc, ← sq, ← pow_mul,
    Nat.mul_comm, pow_mul, neg_one_sq, one_pow, one_mul]
  exact mul_pos h1 h2

theorem cancellation (h : StrictAnti x) {p : ℝ[X]} (hp : p.natDegree < k) :
    ∑ i, p.eval (x i) / denom x i = 0 := by
  have hd : p.degree < ↑(univ : Finset (Fin (k+1))).card :=
    degree_le_natDegree.trans_lt (by rw [card_univ, Fintype.card_fin]; exact_mod_cast hp.trans (Nat.lt_succ_self k))
  have he := Lagrange.coeff_eq_sum (s := univ) h.injective.injOn hd
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff_eq_zero_of_natDegree_lt hp] at he
  exact he.symm

theorem unique (h : StrictAnti x) {p : ℝ[X]} (hp : p.natDegree < k)
    (hs : ∀ i, (-1:ℝ)^i.val * p.eval (x i) ≤ 0) : p = 0 := by
  have hn : ∀ i ∈ (univ : Finset (Fin (k+1))), p.eval (x i) / denom x i ≤ 0 := by
    intro i _
    rw [← mul_div_mul_left _ _ (show (-1:ℝ)^i.val ≠ 0 by positivity)]
    exact div_nonpos_of_nonpos_of_nonneg (hs i) (signed_pos h i).le
  have ht := (sum_eq_zero_iff_of_nonpos hn).mp (cancellation h hp)
  apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h.injective _ (by simp; omega)
  intro i
  exact (div_eq_zero_iff.mp (ht i (mem_univ i))).resolve_right
    (right_ne_zero_of_mul (signed_pos h i).ne')

theorem unique_increasing (h : StrictMono x) {p : ℝ[X]} (hp : p.natDegree < k)
    (hs : ∀ i, (-1:ℝ)^i.val * p.eval (x i) ≤ 0) : p = 0 := by
  have he : p.comp (-X) = 0 := by
    apply unique h.neg
    · simpa [natDegree_comp] using hp
    · intro i
      simpa [eval_comp] using hs i
  simpa [Polynomial.comp_assoc] using congrArg (fun q : ℝ[X] => q.comp (-X)) he

/-- A one-sided contact bound proved by dividing the polynomial at zero. -/
theorem right_slope {p : ℝ[X]} (h0 : p.eval 0 = 0)
    (hb : ∀ u ∈ Set.Ioc (0:ℝ) 1, p.eval u ≤ 0) :
    p.derivative.eval 0 ≤ 0 := by
  obtain ⟨q,rfl⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans h0)
  rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero]
  apply le_of_tendsto ((q.hasDerivAt 0).continuousAt.continuousWithinAt
    (s := Set.Ioi (0 : ℝ))).tendsto
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with u hu
  have hh := hb u hu
  rw [eval_mul, eval_X] at hh
  exact nonpos_of_mul_nonpos_right hh hu.1

end Alternation
