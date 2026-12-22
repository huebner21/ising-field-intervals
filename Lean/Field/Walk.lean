import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fast verification of the simple-cubic walk sum. A telescoping certificate
reduces the two-dimensional binomial summation to a second-order recursion.
The final integer comparison uses only Lean kernel reduction. -/

namespace FieldInterval.Walk

def term (n k : ℕ) : ℤ := (n.choose k : ℤ)^2 * k.centralBinom

def row (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), n.choose k ^ 2 * k.centralBinom

private theorem next_k (n k : ℕ) :
    (n.choose (k+1) : ℤ) * (k+1) = (n.choose k : ℤ) * (n-k : ℤ) := by
  by_cases hk : k ≤ n
  · have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hk] at h
    exact h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k),
      Nat.choose_eq_zero_of_lt (by omega : n < k+1)]

private theorem next_n (n k : ℕ) :
    (n.choose k : ℤ) * (n+1) = ((n+1).choose k : ℤ) * ((n:ℤ)+1-k) := by
  by_cases hk : k ≤ n+1
  · have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk] at h
    exact h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < k)]

private theorem horizontal (n k : ℕ) :
    ((k:ℤ)+1)^3 * term n (k+1) =
      2*(2*k+1)*((n:ℤ)-k)^2 * term n k := by
  have hc := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ k)
  push_cast at hc
  unfold term
  calc
    _ = ((n.choose (k+1) : ℤ) * (k+1))^2 *
        (((k:ℤ)+1)*(k+1).centralBinom) := by ring
    _ = _ := by rw [next_k, hc]; ring

private theorem vertical (n k : ℕ) :
    ((n:ℤ)+1)^2 * term n k = ((n:ℤ)+1-k)^2 * term (n+1) k := by
  unfold term
  calc
    _ = ((n.choose k : ℤ)*(n+1))^2 * k.centralBinom := by ring
    _ = _ := by rw [next_n]; ring

def flux (n k : ℕ) : ℤ := (3*k - 4*n : ℤ)*((k:ℤ)^3 * term n k)

private theorem telescope (n k : ℕ) :
    ((n:ℤ)+2)^2 * (((n:ℤ)+2)^2*term (n+2) k -
       (10*((n:ℤ)+1)^2 + 10*((n:ℤ)+1) + 3)*term (n+1) k +
       9*((n:ℤ)+1)^2*term n k) = flux (n+2) (k+1) - flux (n+2) k := by
  have h := horizontal (n+2) k
  have v := vertical (n+1) k
  have u := vertical n k
  push_cast at h v
  unfold flux
  push_cast
  rw [h]
  let a := (n:ℤ)+1
  have hv : ((n:ℤ)+2)^2 * term (n+1) k =
      ((n:ℤ)+2-k)^2 * term (n+2) k := by linarith only [v]
  calc
    _ = ((n:ℤ)+2)^4 * term (n+2) k -
        (10*a^2 + 10*a + 3) * (((n:ℤ)+2)^2 * term (n+1) k) +
        9*((n:ℤ)+2)^2 * (((n:ℤ)+1)^2 * term n k) := by unfold a; ring
    _ = ((n:ℤ)+2)^4 * term (n+2) k -
        (10*a^2 + 10*a + 3) * (((n:ℤ)+2-k)^2 * term (n+2) k) +
        9*(a-k)^2 * (((n:ℤ)+2)^2 * term (n+1) k) := by
          conv_lhs => rw [u,hv]
          unfold a; ring
    _ = _ := by rw [hv]; unfold a; ring

theorem row_cast (n : ℕ) : (row n : ℤ) = ∑ k ∈ Finset.range (n+1), term n k := by
  unfold row term
  push_cast
  rfl

theorem row_cast_extra (n r : ℕ) :
    (row n : ℤ) = ∑ k ∈ Finset.range (n+1+r), term n k := by
  induction r with
  | zero => exact row_cast n
  | succ r ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ← ih]
    simp [term, Nat.choose_eq_zero_of_lt (by omega : n < n+1+r)]

theorem recurrence (n : ℕ) :
    (n+2)^2*row (n+2) + 9*(n+1)^2*row n = (10*(n+1)^2 + 10*(n+1) + 3)*row (n+1) := by
  have h := Finset.sum_congr (s₁ := Finset.range (n+2+1)) rfl (fun k _ => telescope n k)
  rw [Finset.sum_range_sub] at h
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  have hm : flux (n+2) (n+2+1) = 0 := by simp [flux,term]
  have hz : flux (n+2) 0 = 0 := by simp [flux]
  rw [hm, hz, sub_zero, ← row_cast (n+2), ← row_cast_extra (n+1) 1, ← row_cast_extra n 2] at h
  have hp : ((n:ℤ)+2)^2 ≠ 0 := by positivity
  have he := (mul_eq_zero.mp h).resolve_left hp
  zify
  linarith only [he]

def totals : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
 | 0, _, _, _, _, acc => acc
 | j+1, n, prev, cur, bin, acc =>
    totals j (n+1) cur (((10*n^2+10*n+3)*cur - 9*n^2*prev)/(n+1)^2)
      (2*(2*n+1)*bin/(n+1)) (36*acc+bin*cur)

theorem row_step (n : ℕ) :
    ((10*n^2+10*n+3)*row n - 9*n^2*row (n-1))/(n+1)^2 = row (n+1) := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    rw [Nat.add_sub_cancel, ← recurrence n, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by positivity)]

def numerator : ℕ → ℕ
 | 0 => 0
 | n+1 => 36*numerator n + n.centralBinom*row n

theorem totals_spec (j n : ℕ) :
    totals j n (row (n-1)) (row n) n.centralBinom (numerator n) = numerator (n+j) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [totals, row_step, ← Nat.succ_mul_centralBinom_succ,
      Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
    rw [show n + j.succ = n+1+j by omega]
    exact ih (n+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem integer_bound : numerator (1000+1) * 10^10 < 2502728337 * 6 * 36^1000 := by
  have h : totals (1000+1) 0 1 1 1 0 * 10^10 < 2502728337 * 6 * 36^1000 := by decide +kernel
  have e : totals (1000+1) 0 1 1 1 0 = numerator (1000+1) := totals_spec (1000+1) 0
  rw [e] at h
  exact h

end FieldInterval.Walk
