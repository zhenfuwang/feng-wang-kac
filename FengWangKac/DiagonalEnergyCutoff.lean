import FengWangKac.BernsteinCutoff
import FengWangKac.PairRadial

/-!
# A smooth cutoff away from all particle collisions

For each unordered pair use the complement of a radial Bernstein cutoff
of radius 1 / (n + 1). The product vanishes on an open tube around every
collision diagonal. At a fixed configuration of distinct velocities, it
is identically one for all sufficiently large indices.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {V : Configuration N} {i j : Fin N}

namespace DiagonalEnergy

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def factor (i j : Fin N) (n : ℕ) (V : Configuration N) : ℝ :=
  1 - bernsteinCutoff (radius n) (V i - V j)

theorem factor_smooth (i j : Fin N) (n : ℕ) : ContDiff ℝ ∞ (factor i j n) :=
  contDiff_const.sub ((bernsteinCutoff_smooth _).comp
    ((contDiff_apply ℝ Velocity i).sub (contDiff_apply ℝ Velocity j)))

theorem factor_range (i j : Fin N) (n : ℕ) (V : Configuration N) :
    factor i j n V ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (bernsteinCutoff_range _ _).2,
    sub_le_self _ (bernsteinCutoff_range _ _).1⟩

theorem factor_eventually_one (hv : V i ≠ V j) :
    ∀ᶠ n in atTop, factor i j n V = 1 := by
  have h : Tendsto (fun n => 2 * radius n) atTop (𝓝 0) := by
    simpa [radius] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  filter_upwards [h.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))]
    with n hn
  have hz : bernsteinCutoff (radius n) (V i - V j) = 0 := by
    by_contra hne
    have hm := bernsteinCutoff_support (radius_pos n) (show V i - V j ∈
      Function.support (bernsteinCutoff (radius n)) from hne)
    rw [mem_closedBall, dist_zero_right] at hm
    exact not_le.mpr hn hm
  rw [factor,hz,sub_zero]

def edges (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

def block (S : Finset (Fin N × Fin N)) (n : ℕ) : Configuration N → ℝ :=
  ∏ p ∈ S, factor p.1 p.2 n

theorem block_apply (S : Finset (Fin N × Fin N)) (n : ℕ) (V : Configuration N) :
    block S n V = ∏ p ∈ S, factor p.1 p.2 n V :=
  Finset.prod_apply _ _ _

theorem block_smooth (S : Finset (Fin N × Fin N)) (n : ℕ) : ContDiff ℝ ∞ (block S n) :=
  contDiff_prod' fun p _ => factor_smooth p.1 p.2 n

theorem block_range (S : Finset (Fin N × Fin N)) (n : ℕ) (V : Configuration N) :
    block S n V ∈ Icc 0 1 := by
  rw [block_apply]
  exact ⟨Finset.prod_nonneg fun _ _ => (factor_range _ _ n V).1,
    Finset.prod_le_one (fun _ _ => (factor_range _ _ n V).1)
      (fun _ _ => (factor_range _ _ n V).2)⟩

end DiagonalEnergy

open DiagonalEnergy

/-- The cutoff includes one factor for each unordered pair. -/
def diagonalCutoff (n : ℕ) : Configuration N → ℝ := block (edges N) n

theorem diagonalCutoff_smooth (n : ℕ) :
    ContDiff ℝ ∞ (diagonalCutoff (N := N) n) := block_smooth _ n

theorem diagonalCutoff_range (n : ℕ) (V : Configuration N) :
    diagonalCutoff n V ∈ Icc 0 1 := block_range _ n V

private theorem cutoff_zero_ordered (hij : i < j) {n : ℕ} (hv : ‖V i - V j‖ ≤ radius n) :
    diagonalCutoff n V = 0 := by
  rw [diagonalCutoff,block_apply]
  apply Finset.prod_eq_zero (i := (i,j)) (by simp [edges,hij])
  exact sub_eq_zero.mpr (bernsteinCutoff_one (radius_pos n) hv).symm

theorem diagonalCutoff_zero_of_close (hij : i ≠ j) {n : ℕ}
    (hv : ‖V i - V j‖ ≤ radius n) : diagonalCutoff n V = 0 := by
  rcases hij.lt_or_gt with h | h
  · exact cutoff_zero_ordered h hv
  · rw [norm_sub_rev] at hv
    exact cutoff_zero_ordered h hv

theorem diagonalCutoff_eventually_zero (n : ℕ) (hij : i ≠ j) (hv : V i = V j) :
    ∀ᶠ W in 𝓝 V, diagonalCutoff n W = 0 := by
  have hc : Continuous (fun W : Configuration N => ‖W i - W j‖) := by fun_prop
  have hl : ‖V i - V j‖ < radius n := by simpa [hv] using radius_pos n
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl)] with W hw
  exact diagonalCutoff_zero_of_close hij (le_of_lt hw)

theorem diagonalCutoff_support_distinct {n : ℕ}
    (hv : V ∈ tsupport (diagonalCutoff n)) : Function.Injective V := by
  intro i j he
  by_contra hij
  exact (notMem_tsupport_iff_eventuallyEq.mpr (diagonalCutoff_eventually_zero n hij he)) hv

theorem diagonalCutoff_eventually_one (hv : Function.Injective V) :
    ∀ᶠ n in atTop, diagonalCutoff n V = 1 := by
  have h : ∀ᶠ n in atTop, ∀ p : ↥(edges N), factor p.val.1 p.val.2 n V = 1 :=
    Filter.eventually_all.mpr fun p =>
      factor_eventually_one (hv.ne (Finset.mem_filter.mp p.property).2.ne)
  filter_upwards [h] with n hn
  rw [diagonalCutoff,block_apply]
  exact Finset.prod_eq_one fun p hp => hn ⟨p,hp⟩

theorem diagonalCutoff_ae_one :
    ∀ᵐ V : Configuration N ∂volume, ∀ᶠ n in atTop, diagonalCutoff n V = 1 := by
  have h : ∀ᵐ V : Configuration N ∂volume, ∀ i j : Fin N, i ≠ j → V i ≠ V j := by
    simp only [ae_all_iff]
    exact fun _ _ h => ae_velocities_ne h
  filter_upwards [h] with V hV
  exact diagonalCutoff_eventually_one fun i j he => by_contra fun hne => hV i j hne he

end FengWangKac
