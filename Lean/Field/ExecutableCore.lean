import Field.Data

/-! # Exact rational truncated polynomial arithmetic

Only the first L entries are needed. The executable code computes these
entries in arrays, with zero used out of range. The representation theorem
is stated coefficientwise over the reals.
-/
namespace FieldInterval.Exec
open Polynomial

structure Vec where
  read : ℕ → ℚ

instance : CoeFun Vec (fun _ => ℕ → ℚ) := ⟨Vec.read⟩

@[noinline] def table (L : ℕ) (f : Vec) : Vec :=
  let v := Array.ofFn (fun i : Fin L => f i.val)
  ⟨fun i => v[i]?.getD 0⟩

def one : Vec := ⟨fun i => if i = 0 then 1 else 0⟩
def add (f g : Vec) : Vec := ⟨fun i => f i + g i⟩
def sub (f g : Vec) : Vec := ⟨fun i => f i - g i⟩
def mul (c : ℚ) (f : Vec) : Vec := ⟨fun i => c * f i⟩
def shift (f : Vec) : Vec := ⟨fun
  | 0 => 0
  | i+1 => f i⟩

/-- Solve (1−qX)P=F, from constant coefficient upward. -/
def divideTerm (q : ℚ) (f : Vec) : ℕ → ℚ
  | 0 => f 0
  | i+1 => f (i+1) + q * divideTerm q f i

def divide (q : ℚ) (f : Vec) : Vec := ⟨divideTerm q f⟩

/-- An executable constructor. The support is computed by decidable
rational comparison, without noncomputable polynomial arithmetic. -/
def polynomial (L : ℕ) (f : Vec) : ℚ[X] :=
  ⟨⟨(Finset.range L).filter (fun i => f i ≠ 0), (fun i => if i < L then f i else 0),
    (by intro i; by_cases hi : i < L <;> simp [hi])⟩⟩

def Rep (L : ℕ) (f : Vec) (P : ℝ[X]) : Prop :=
  ∀ i < L, (f i : ℝ) = P.coeff i

variable {L : ℕ} {f g : Vec} {P Q : ℝ[X]}

theorem Rep.table (hf : Rep L f P) : Rep L (table L f) P := by
  intro i hi
  simpa [Exec.table, hi] using hf i hi

theorem rep_one (L : ℕ) : Rep L one 1 := by
  intro i _
  by_cases hi : i = 0 <;> simp [one,coeff_one,hi]

theorem Rep.add (hf : Rep L f P) (hg : Rep L g Q) : Rep L (add f g) (P+Q) := by
  intro i hi
  simp only [Exec.add, Rat.cast_add, coeff_add, hf i hi, hg i hi]

theorem Rep.sub (hf : Rep L f P) (hg : Rep L g Q) : Rep L (sub f g) (P-Q) := by
  intro i hi
  simp only [Exec.sub, Rat.cast_sub, coeff_sub, hf i hi, hg i hi]

theorem Rep.mul (hf : Rep L f P) {q : ℚ} {c : ℝ} (hc : (q : ℝ) = c) :
    Rep L (mul q f) (C c * P) := by
  intro i hi
  simp only [Exec.mul, Rat.cast_mul, coeff_C_mul, hc, hf i hi]

theorem Rep.shift (hf : Rep L f P) : Rep L (shift f) (X*P) := by
  intro i hi
  cases i with
  | zero => simp [Exec.shift]
  | succ i => simp [Exec.shift, hf i (by omega)]

theorem Rep.divide (hf : Rep L f P) {q : ℚ} {c : ℝ} (hc : (q : ℝ) = c)
    (he : (1 - C c * X) * Q = P) : Rep L (divide q f) Q := by
  subst P
  rw [sub_mul, one_mul, mul_assoc] at hf
  intro i hi
  induction i with
  | zero =>
    simp only [Exec.divide, divideTerm, hf 0 hi, coeff_sub, coeff_C_mul, coeff_X_mul_zero]; ring
  | succ i ih =>
    unfold Exec.divide at *; dsimp only at *; rw [divideTerm, Rat.cast_add, Rat.cast_mul, hc, ih (by omega), hf _ hi,
      coeff_sub, coeff_C_mul, coeff_X_mul]; ring

theorem Rep.polynomial (hf : Rep L f P) (hd : P.natDegree < L) :
    (polynomial L f).map (algebraMap ℚ ℝ) = P := by
  ext i
  rw [coeff_map]
  change ((if i < L then f i else 0 : ℚ) : ℝ) = _
  split
  · exact hf i ‹_›
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Rat.cast_zero]

/-- Multiplication by the affine argument 2sX−1. -/
def affine (s : ℚ) (f : Vec) : Vec := sub (mul (2*s) (shift f)) f

def pair (L : ℕ) (s : ℚ) : ℕ → Vec × Vec
  | 0 => (one, affine s one)
  | n+1 =>
    let (a,b) := pair L s n
    (b, table L (sub (mul 2 (affine s b)) a))

def T (L : ℕ) (s : ℚ) (n : ℕ) : Vec := (pair L s n).1

theorem Rep.affine (hf : Rep L f P) {s : ℚ} {w : ℝ} (hs : (s:ℝ) = 1 - w^2) :
    Rep L (affine s f) ((1-2*Kernel.scale w)*P) := by
  have he : ((2*s:ℚ):ℝ) = 2 * (1-w^2) := by push_cast; rw [hs]
  have H := (hf.shift.mul he).sub hf
  rw [show (1-2*Kernel.scale w)*P = C (2*(1-w^2))*(X*P) - P by
    rw [Kernel.scale, map_mul, map_ofNat]; ring]
  exact H

theorem pair_spec (L : ℕ) {s : ℚ} {w : ℝ} (hs : (s:ℝ) = 1-w^2) (n : ℕ) :
    Rep L (pair L s n).1 ((Kernel.T n).comp (Kernel.scale w)) ∧
    Rep L (pair L s n).2 ((Kernel.T (n+1)).comp (Kernel.scale w)) := by
  induction n with
  | zero =>
    rw [pair]
    constructor
    · simpa [Kernel.T] using rep_one L
    · simpa [Kernel.T, sub_comp, mul_comp] using (rep_one L).affine hs
  | succ n ih =>
    rw [pair]
    refine ⟨ih.2,?_⟩
    have H := (((ih.2.affine hs).mul (show ((2:ℚ):ℝ) = 2 by norm_num)).sub ih.1).table
    rw [Kernel.T, sub_comp, mul_comp, mul_comp, sub_comp, mul_comp]
    simpa [map_ofNat, mul_assoc] using H

theorem T_spec (L : ℕ) {s : ℚ} {w : ℝ} (hs : (s:ℝ) = 1-w^2) (n : ℕ) :
    Rep L (T L s n) ((Kernel.T n).comp (Kernel.scale w)) := (pair_spec L hs n).1

end FieldInterval.Exec
