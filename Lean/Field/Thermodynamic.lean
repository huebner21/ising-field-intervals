import Field.Factorization
import Field.LeeYangSeries
import Field.Certified

/-! # From paired torus partition functions to PhysicalRows
The hypotheses isolate the circle theorem, thermodynamic convergence,
row stabilization and inequalities for the infinite-volume model.
The critical coupling is defined by the right limit of the magnetization. -/
noncomputable section
namespace FieldInterval
open Polynomial Real MeasureTheory Filter Set Topology
open Torus

def critical (M : ℝ → ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ 0 < M t}

theorem critical_nonneg (M : ℝ → ℝ) : 0 ≤ critical M := Real.sInf_nonneg fun _ h => h.1

theorem positive_field {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : ∃ h : ℝ, 0 < h ∧ tanh h = u := by
  have ha : 0 < 1-u := by linarith [hu.2]
  have hb : 0 < 1+u := by linarith [hu.1]
  have hu' : 0 < LeeYang.activity u := div_pos ha hb
  have hu'' : LeeYang.activity u < 1 := (div_lt_one hb).mpr (by linarith [hu.1])
  let h := -log (LeeYang.activity u) / 2
  have hh : 0 < h := by unfold h; linarith [log_neg hu' hu'']
  refine ⟨h,hh,?_⟩
  have e : LeeYang.activity (tanh h) = LeeYang.activity u := by
    rw [LeeYang.activity_eq,show -2*h = log (LeeYang.activity u) by unfold h; ring,exp_log hu']
  have hc : 0 < 1 + tanh h := by linarith [(LeeYang.tanh_mem hh).1]
  unfold LeeYang.activity at e
  have := (div_eq_div_iff hc.ne' hb.ne').mp e
  nlinarith

structure Temperature (d : ℕ) (rows : ℕ → ℚ[X]) (M χ : ℝ → ℝ)
    (y : ℚ) (m : ℝ → ℝ) (p : ℕ → LeeYang.Roots) : Prop where
  circle : ∀ n, Factorization d n (K y) (p n)
  limit : ∀ h : ℝ, 0 < h →
    Tendsto (fun n => mag d n (K y) h) atTop (𝓝 (m (tanh h)))
  stabilize : ∀ j, ∀ᶠ n in atTop, (p n).row j = rowValue rows y j
  right : Tendsto (fun h => m (tanh h)) (𝓝[>] 0) (𝓝 (M (K y)))
  monotone : MonotoneOn (fun h => m (tanh h)) (Ioi 0)
  ghs : K y < critical M → ∀ h : ℝ, 0 < h → m (tanh h) ≤ h*χ (K y)

variable {d : ℕ} {rows : ℕ → ℚ[X]} {M χ : ℝ → ℝ}
    {y : ℚ} {m : ℝ → ℝ} {p : ℕ → LeeYang.Roots}

theorem Temperature.law (T : Temperature d rows M χ y m p) :
    ∃ μ, LeeYang.Law m (rowValue rows y) μ := by
  apply LeeYang.limiting_law
  refine LeeYang.FiniteData.of_stabilization p ?_ T.stabilize
  intro u hu
  obtain ⟨h,hh,rfl⟩ := positive_field hu
  have hh' := T.limit h hh
  simp_rw [fun n => mag_eq (T.circle n) hh] at hh'
  exact hh'

theorem Temperature.series (T : Temperature d rows M χ y m p) {h : ℝ} (hh : 0 < h) :
    HasSum (fun j => rowValue rows y j * (1-(tanh h)^2)^j) (m (tanh h) / tanh h) := by
  obtain ⟨_,hl⟩ := T.law
  exact hl.series (LeeYang.tanh_mem hh)

theorem Temperature.ordered (T : Temperature d rows M χ y m p) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    M (K y) ≤ m u := by
  obtain ⟨h,hh,rfl⟩ := positive_field hu
  apply le_of_tendsto T.right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with t ht ht'
  exact T.monotone ht hh (le_of_lt ht')

def LatticeData (d : ℕ) (rows : ℕ → ℚ[X]) (M χ : ℝ → ℝ) (lo hi : ℚ) : Prop :=
  ∀ y ∈ Icc lo hi, ∃ m p, Temperature d rows M χ y m p

theorem LatticeData.physical {lo hi : ℚ} (H : LatticeData d rows M χ lo hi) :
    PhysicalRows rows (critical M) M χ lo hi := by
  intro y hy
  obtain ⟨m,p,T⟩ := H y hy
  obtain ⟨μ,hμ⟩ := T.law
  exact ⟨m,μ,hμ,fun _ _ h => T.ordered h,T.ghs⟩

end FieldInterval
