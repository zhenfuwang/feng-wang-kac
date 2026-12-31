import FengWangKac.BoltzmannFlowLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # Hilbert projection and comparison of implicit costs -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A B : Form E} {x y z : E} {h s t M K : ℝ} {C : Set E}
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {S : ι → Form E}

/-- Orthogonality characterization of the metric projection onto a closed convex set. -/
structure Projects (C : Set E) (y z : E) : Prop where
  mem : z ∈ C
  dot : ∀ x ∈ C, ⟪y-z,x-z⟫_ℝ ≤ 0

theorem project (hc : IsClosed C) (hv : Convex ℝ C) (hx : x ∈ C) (y : E) :
    ∃ z, Projects C y z := by
  obtain ⟨z,hz,he⟩ := exists_norm_eq_iInf_of_complete_convex ⟨x,hx⟩ hc.isComplete hv y
  exact ⟨z,hz,(norm_eq_iInf_iff_real_inner_le_zero hv hz).mp he⟩

omit [CompleteSpace E] in
theorem Projects.norm (hp : Projects C y z) (hx : x ∈ C) :
    ‖z-x‖^2 + ‖y-z‖^2 ≤ ‖y-x‖^2 := by
  rw [show y-x = (y-z)-(x-z) by abel,norm_sub_sq_real (y-z) (x-z),norm_sub_rev z x]
  linarith only [hp.dot x hx]

omit [CompleteSpace E] in
theorem Projects.fixed (hp : Projects C y z) (T : E →ₗᵢ[ℝ] E)
    (hT : MapsTo T C C) (hy : T y = y) : T z = z := by
  have hn := hp.norm (hT hp.mem)
  rw [show y - T z = T (y-z) by rw [map_sub,hy],T.norm_map] at hn
  have he : ‖z - T z‖^2 ≤ 0 := by linarith only [hn]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (he.antisymm (sq_nonneg _))))).symm

/-- Strong resolvent limit. Only used on increasing families. -/
def step (S : ι → Form E) (hh : 0 ≤ h) (x : E) :=
  limUnder atTop fun i => (S i).resolvent hh x

theorem step_limit (hm : Form.Increasing S) (hh : 0 ≤ h) (x : E) :
    Tendsto (fun i => (S i).resolvent hh x) atTop (𝓝 (step S hh x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hm.step_cauchy hh x))

omit [CompleteSpace E] in
theorem energy_continuous (A : Form E) : Continuous A.energy :=
  A.op.continuous.inner continuous_id

/-- The supporting hyperplane at a metric projection tests the energy tangent. -/
theorem projected_tangent (A : Form E) (hh : 0 ≤ h) (y z : E) :
    h * A.energy (A.resolvent hh z) + 2 * ‖z - A.resolvent hh z‖^2 ≤
      h * A.energy y + 2 * ⟪y-z,A.resolvent hh z-z⟫_ℝ := by
  let r := A.resolvent hh z
  have he : h * ⟪A.op r, y-r⟫_ℝ = -⟪y-z,r-z⟫_ℝ + ‖z-r‖^2 := by
    rw [← real_inner_smul_left,← show z-r = h • A.op r from A.residual hh z,
      show y-r = (y-z)+(z-r) by abel,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_comm (y-z) (z-r),show r-z = -(z-r) by abel,inner_neg_right,neg_neg]
  change h * A.energy r + 2 * ‖z-r‖^2 ≤ h * A.energy y + 2 * ⟪y-z,r-z⟫_ℝ
  linarith only [he,mul_le_mul_of_nonneg_left (A.tangent r y) hh]

theorem projected_step (hm : Form.Increasing S) (hp : Projects C y z) (hh : 0 ≤ h)
    (hc : step S hh z ∈ C) (hb : ∀ i, (S i).energy y ≤ M) (i : ι) :
    h * (S i).energy (step S hh z) + 2 * ‖z - step S hh z‖^2 ≤ h * M := by
  have hr := step_limit hm hh z
  refine le_trans (b := h * M + 2 * ⟪y-z,step S hh z-z⟫_ℝ) ?_
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hp.dot _ hc)))
  refine le_of_tendsto_of_tendsto
    (((((energy_continuous (S i)).tendsto _).comp hr).const_mul h).add
      (((tendsto_const_nhds.sub hr).norm.pow 2).const_mul 2))
    (tendsto_const_nhds.add
      ((tendsto_const_nhds.inner (hr.sub tendsto_const_nhds)).const_mul 2)) ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (add_le_add (mul_le_mul_of_nonneg_left (hm hj _) hh) le_rfl).trans
    ((projected_tangent (S j) hh y z).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hb j) hh) le_rfl))

/-- Transfer of all upper bounds for energies along an increasing family. -/
def Smaller (S : ι → Form E) (z y : E) :=
  ∀ M, (∀ i, (S i).energy y ≤ M) → ∀ i, (S i).energy z ≤ M

/-- A criterion for the metric projection to decrease the limiting quadratic form.
Only the normal component of the limiting resolvent displacement is tested. -/
theorem smaller_of_step (hm : Form.Increasing S) (hp : Projects C y z)
    (hr : ∀ h, ∀ hh : 0 < h, step S hh.le z ∈ C) :
    Smaller S z y := by
  intro M hb i
  let r h := step S (abs_nonneg h) z
  have hn : ∀ᶠ h in 𝓝[>] (0:ℝ),
      |h| * (S i).energy (r h) + 2 * ‖z-r h‖^2 ≤ |h| * M := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact projected_step hm hp (abs_nonneg h)
      (hr _ (abs_pos.mpr (show 0 < h from hh).ne')) hb i
  have hm₀ : Tendsto (fun h : ℝ => |h| * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_abs.tendsto (0:ℝ)) (s := Ioi 0)).mul_const M
  have hz : Tendsto r (𝓝[>] 0) (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (show Tendsto (fun h : ℝ => √(|h| * M)) (𝓝[>] 0) (𝓝 0) by
        simpa only [sqrt_zero] using hm₀.sqrt)
    filter_upwards [hn] with h hh
    rw [norm_sub_rev]
    apply Real.le_sqrt_of_sq_le
    linarith only [hh,sq_nonneg ‖z-r h‖,mul_nonneg (abs_nonneg h) ((S i).nonneg (r h))]
  refine le_of_tendsto (((energy_continuous (S i)).tendsto _).comp hz) ?_
  filter_upwards [hn,self_mem_nhdsWithin] with h hh hp'
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (show 0 < h from hp').ne')
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sq_nonneg ‖z-r h‖))).trans hh

end ParticleFI
end FengWangKac.Boltzmann
