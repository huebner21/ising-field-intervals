import Field.Comparison
import Mathlib.Algebra.BigOperators.Field
/-! Pairing and normalizing the positive and negative barycentric masses. -/
noncomputable section
namespace FieldInterval
open Polynomial Finset Alternation
variable {L : ℕ} {x : Fin (L+1) → ℝ} {w c : ℝ}

def moments (x a : Fin (L+1) → ℝ) : Fin L → ℝ :=
  fun j => ∑ i, a i * (x i)^j.val

/-- Only atoms strictly below 1 are tested. This is a necessary test for
any rule valid on all probability laws with finite inverse moment. -/
def OnAtoms (L : ℕ) (w c : ℝ) (S : (Fin L → ℝ) → ℝ) : Prop :=
  ∀ x a : Fin (L+1) → ℝ, (∀ i, x i ∈ Set.Ico (0:ℝ) 1) →
    (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
    (∑ i, a i * R w (x i)) ≤ S (moments x a) ∧
      S (moments x a) ≤ c * ∑ i, a i * (1 - x i)⁻¹

def leftMass (x : Fin (L+1) → ℝ) (i : Fin (L+1)) :=
  if Even i.val then (denom x i)⁻¹ else 0
def rightMass (x : Fin (L+1) → ℝ) (i : Fin (L+1)) :=
  if Even i.val then 0 else -(denom x i)⁻¹

theorem denom_ne (hx : StrictAnti x) (i : Fin (L+1)) : denom x i ≠ 0 :=
  right_ne_zero_of_mul (signed_pos hx i).ne'

theorem leftMass_nn (hx : StrictAnti x) (i : Fin (L+1)) : 0 ≤ leftMass x i := by
  unfold leftMass
  split
  next he =>
    have hh := signed_pos hx i
    rw [he.neg_one_pow, one_mul] at hh
    exact (inv_pos.mpr hh).le
  next => exact le_rfl

theorem rightMass_nn (hx : StrictAnti x) (i : Fin (L+1)) : 0 ≤ rightMass x i := by
  unfold rightMass
  split
  next => exact le_rfl
  next he =>
    have hh := signed_pos hx i
    rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul] at hh
    rw [← inv_neg]
    exact (inv_pos.mpr hh).le

theorem left_total_pos (hx : StrictAnti x) : 0 < ∑ i, leftMass x i := by
  have hh := signed_pos hx 0
  simp at hh
  have hp : 0 < leftMass x 0 := by simpa [leftMass] using inv_pos.mpr hh
  exact hp.trans_le (single_le_sum (f := leftMass x) (fun i _ => leftMass_nn hx i) (mem_univ _))

theorem right_total_pos (hL : 2 ≤ L) (hx : StrictAnti x) :
    0 < ∑ i, rightMass x i := by
  let j : Fin (L+1) := ⟨1,by omega⟩
  have hh := signed_pos hx j
  have ho : Odd j.val := odd_one
  rw [ho.neg_one_pow, neg_one_mul] at hh
  have hp : 0 < rightMass x j := by
    rw [rightMass, if_neg (Nat.not_even_iff_odd.mpr ho), ← inv_neg]
    exact inv_pos.mpr hh
  exact hp.trans_le (single_le_sum (f := rightMass x) (fun i _ => rightMass_nn hx i) (mem_univ _))

theorem match_poly (hx : StrictAnti x) {p : ℝ[X]} (hp : p.natDegree < L) :
    ∑ i, leftMass x i * p.eval (x i) = ∑ i, rightMass x i * p.eval (x i) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← cancellation hx hp]
  apply sum_congr rfl
  intro i _
  unfold leftMass rightMass
  split <;> ring

theorem match_total (hL : 2 ≤ L) (hx : StrictAnti x) :
    ∑ i, leftMass x i = ∑ i, rightMass x i := by
  have he := match_poly (p := 1) hx (by simp; omega)
  simpa using he

theorem match_moments (hx : StrictAnti x) (t : ℝ) :
    moments x (fun i => leftMass x i / t) = moments x (fun i => rightMass x i / t) := by
  funext j
  have he := match_poly (p := X^j.val) hx (by rw [natDegree_X_pow]; exact j.isLt)
  simp only [eval_pow, eval_X] at he
  simp only [moments, div_mul_eq_mul_div, ← Finset.sum_div, he]

def gap (w c : ℝ) (x : Fin (L+1) → ℝ) : ℝ :=
  ∑ i, if Even i.val then R w (x i) / denom x i else
    c * (1-x i)⁻¹ / denom x i

theorem gap_split :
    gap w c x = ∑ i, leftMass x i * R w (x i) -
      c * ∑ i, rightMass x i * (1 - x i)⁻¹ := by
  rw [gap, Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold leftMass rightMass
  split <;> ring

theorem gap_nonpos (hL : 2 ≤ L) (hx : StrictAnti x)
    (hu : ∀ i, x i ∈ Set.Ico (0:ℝ) 1) {S : (Fin L → ℝ) → ℝ}
    (h : OnAtoms L w c S) : gap w c x ≤ 0 := by
  let t := ∑ i, leftMass x i
  have ht : 0 < t := left_total_pos hx
  have h1 := (h x (fun i => leftMass x i / t) hu
    (fun i => div_nonneg (leftMass_nn hx i) ht.le)
    (by rw [← Finset.sum_div]; exact div_self ht.ne')).1
  have h2 := (h x (fun i => rightMass x i / t) hu
    (fun i => div_nonneg (rightMass_nn hx i) ht.le)
    (by rw [← Finset.sum_div, ← match_total hL hx]; exact div_self ht.ne')).2
  rw [match_moments hx] at h1
  have he := h1.trans h2
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc] at he
  rw [gap_split, sub_nonpos]
  exact (div_le_div_iff_of_pos_right ht).mp he

end FieldInterval
