import Field.LeeYangLimit
import Field.Data
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! # The finite periodic Hamiltonian and its high-field normalization
Side 2(n+2) avoids loops and repeated bonds. The bond sum uses just the
positive direction on each axis. A true Boolean means a flipped spin. -/
noncomputable section
namespace FieldInterval.Torus
open Finset Real MeasureTheory Filter Set Topology Polynomial
open LeeYang (Roots)

abbrev Site (d n : ℕ) := Fin d → ZMod (2*n+4)
abbrev Spins (d n : ℕ) := Site d n → Bool

variable {d n : ℕ}

def shift (i : Fin d) : Site d n ≃ Site d n :=
  Equiv.addRight (fun j => if i = j then 1 else 0)

def bit (s : Spins d n) (x : Site d n) : ℕ := if s x then 1 else 0
def spin (s : Spins d n) (x : Site d n) : ℝ := 1 - 2*bit s x
def count (s : Spins d n) := ∑ x, bit s x
def internal (s : Spins d n) := ∑ i : Fin d, ∑ x, bit s x * bit s (shift i x)
def size (d n : ℕ) : ℝ := Fintype.card (Site d n)
def total (s : Spins d n) := ∑ x, spin s x
def bonds (s : Spins d n) := ∑ i : Fin d, ∑ x, spin s x * spin s (shift i x)
def gibbs (t h : ℝ) (s : Spins d n) := exp (t*bonds s + h*total s)
def partition (d n : ℕ) (t h : ℝ) := ∑ s : Spins d n, gibbs t h s
def mag (d n : ℕ) (t h : ℝ) :=
  (∑ s : Spins d n, total s * gibbs t h s) / (size d n * partition d n t h)

theorem internal_le (s : Spins d n) : internal s ≤ d * count s := by
  calc
    internal s ≤ ∑ _i : Fin d, ∑ x, bit s x := by
      refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
      unfold bit
      split_ifs <;> simp
    _ = _ := by simp [count]

theorem total_eq (s : Spins d n) : total s = size d n - 2*count s := by
  simp [total,spin,size,count,sum_sub_distrib,mul_sum]

theorem bonds_eq (s : Spins d n) :
    bonds s = d*size d n - 4*((d:ℝ)*count s - internal s) := by
  have H (i : Fin d) : (∑ x, spin s x * spin s (shift i x)) =
      size d n - 4*count s + 4*(∑ x, (bit s x:ℝ)*bit s (shift i x)) := by
    have hu := (shift (n:=n) i).sum_comp (fun x => (bit s x:ℝ))
    simp only [spin,show ∀ a b : ℝ, (1-2*a)*(1-2*b) = 1-2*a-2*b+4*(a*b) by
      intros; ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu]
    simp [size,count]
    ring
  simp only [bonds,H,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum, internal, Nat.cast_sum, Nat.cast_mul]
  ring

theorem normalized_weight (t h : ℝ) (s : Spins d n) :
    gibbs t h s / exp ((d*t+h)*size d n) =
      exp (-2*h)^count s * exp (-4*t)^(d*count s - internal s) := by
  rw [gibbs,← exp_sub,← exp_nat_mul,← exp_nat_mul,← exp_add,total_eq,bonds_eq,
    Nat.cast_sub (internal_le s),Nat.cast_mul]
  congr 1
  ring

theorem normalized_partition (d n : ℕ) (t h : ℝ) :
    partition d n t h / exp ((d*t+h)*size d n) =
      ∑ s : Spins d n, exp (-2*h)^count s * exp (-4*t)^(d*count s - internal s) := by
  simp only [partition, sum_div, normalized_weight]

end FieldInterval.Torus
