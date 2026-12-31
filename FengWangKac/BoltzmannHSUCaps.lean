import FengWangKac.BoltzmannLongPolarNull
import FengWangKac.BoltzmannHardSphereKernel

/-! # Small caps under the uniform scattering law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

def rim (δ x : ℝ) : ℝ := if 1 - δ ≤ x then 1 else 0

theorem rim_meas (δ : ℝ) : Measurable (rim δ) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem rim_bound (δ x : ℝ) : rim δ x ∈ Icc (0:ℝ) 1 := by
  unfold rim
  split <;> simp

theorem rim_int (δ : ℝ) (e : Direction) :
    Integrable (fun σ => rim δ (dot e σ)) surface := by
  refine (integrable_const (1:ℝ)).mono'
    ((rim_meas δ).comp (measurable_dot e)).aestronglyMeasurable ?_
  filter_upwards with σ
  rw [Real.norm_of_nonneg (rim_bound _ _).1]
  exact (rim_bound _ _).2

theorem tiny_caps (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ e : Direction, (∫ σ, rim δ (dot e σ) ∂surface) ≤ ε := by
  let δ : ℕ → ℝ := fun k => 1 / ((k:ℝ)+1)
  have he : Tendsto (fun k => ∫ σ, rim (δ k) (dot pole σ) ∂surface) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _ : Direction, (0:ℝ) ∂surface by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun k => (rim_int (δ k) pole).1) (integrable_const _) (fun k => ?_) ?_
    · filter_upwards with σ
      rw [Real.norm_of_nonneg (rim_bound _ _).1]
      exact (rim_bound _ _).2
    filter_upwards [LongTime.angle_null (measurableSet_singleton 0) (measure_singleton _)] with σ hσ
    have hl : dot pole σ < 1 := lt_of_le_of_ne (abs_le.mp (abs_dot pole σ)).2 fun h =>
      hσ (by rw [h,Real.arccos_one]; exact mem_singleton _)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.mpr hl))] with k hk
    exact (if_neg (show ¬ 1 - δ k ≤ dot pole σ from not_le.mpr (by unfold δ; linarith))).symm
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds hε)).exists
  refine ⟨δ k,⟨by unfold δ; positivity,div_le_self (by norm_num) (by simp)⟩,fun e => ?_⟩
  exact (angular_integral (rim (δ k)) e pole).le.trans hk.le

def north (v : Velocity) : Direction := incoming (v,0)

theorem north_eq (v : Velocity) : ‖v‖ • (north v : Velocity) = v := by
  simpa [speed,relative,north] using relative_eq (v,0)

theorem north_meas : Measurable north :=
  measurable_incoming.comp (measurable_id.prodMk measurable_const)

def bisector (p : Pair) : Direction := north (p.1 + p.2)

theorem cross_energy (p : Pair) : speed p * ‖p.1 + p.2‖ ≤ energy p := by
  have h : speed p ^2 + ‖p.1+p.2‖^2 = 2*energy p := by
    unfold speed relative energy
    rw [norm_sub_sq_real,norm_add_sq_real]
    ring
  linarith only [h,sq_nonneg (speed p - ‖p.1+p.2‖)]

theorem outside_cap (p : Pair) (σ : Direction) (hδ : δ ≤ 1)
    (h : dot (bisector p) σ < 1 - δ) :
    ‖(outgoing p σ).1‖^2 ≤ (1-δ/2) * energy p := by
  have hi : ‖(outgoing p σ).1‖^2 - ‖(outgoing p σ).2‖^2 =
      speed p * ‖p.1 + p.2‖ * dot (bisector p) σ := by
    rw [dot,bisector,mul_assoc,← real_inner_smul_left,north_eq,
      ← real_inner_smul_right,← relative_outgoing,← momentum]
    rw [relative,inner_add_left,inner_sub_right,inner_sub_right,real_inner_comm
      (outgoing p σ).2 (outgoing p σ).1,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  have hk := (mul_le_mul_of_nonneg_left h.le
    (mul_nonneg (speed_nonneg p) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (cross_energy p) (sub_nonneg.mpr hδ))
  have hx : ‖(outgoing p σ).1‖^2 + ‖(outgoing p σ).2‖^2 = energy p := energy_outgoing _ _
  linarith only [hx,hi,hk]

end FengWangKac.Boltzmann.HSU
