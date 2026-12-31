import FengWangKac.BoltzmannHSUamRemote

/-! # A compactly supported smooth kernel with variable vanishing order -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

def bump : ContDiffBump (0 : Velocity) := ⟨1/2,1,by norm_num,by norm_num⟩

def core (n : ℕ) (v : Velocity) := (bump v)^(n+1)

def area (n : ℕ) := ∫ v, core n v

theorem core_smooth (n : ℕ) : ContDiff ℝ 2 (core n) := bump.contDiff.pow _

theorem core_range (n : ℕ) (v : Velocity) : core n v ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg bump.nonneg _,pow_le_one₀ bump.nonneg bump.le_one⟩

theorem core_zero (n : ℕ) (hv : 1 ≤ ‖v‖) : core n v = 0 := by
  have h : bump v = 0 := bump.zero_of_le_dist (by simpa [bump])
  simp [core,h]

theorem core_compact (n : ℕ) : HasCompactSupport (core n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Velocity) 1)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hv (core_zero n h.le)

theorem core_int (n : ℕ) : Integrable (core n) :=
  (core_smooth n).continuous.integrable_of_hasCompactSupport (core_compact n)

theorem area_pos (n : ℕ) : 0 < area n := by
  have h : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  exact integral_pos_of_integrable_nonneg_nonzero (x := (0:Velocity)) (core_smooth n).continuous
    (core_int n) (fun _ => (core_range _ _).1) (by simp [core,h])

def scale (n : ℕ) (δ : ℝ) := (δ^3 * area n)⁻¹

theorem scale_pos (n : ℕ) (hd : 0 < δ) : 0 < scale n δ :=
  inv_pos.mpr (mul_pos (pow_pos hd _) (area_pos _))

def kernel (n : ℕ) (δ : ℝ) (v : Velocity) :=
  scale n δ * core n (δ⁻¹ • v)

theorem kernel_smooth (n : ℕ) (δ : ℝ) : ContDiff ℝ 2 (kernel n δ) :=
  contDiff_const.mul ((core_smooth n).comp (contDiff_const.smul contDiff_id))

theorem kernel_range (n : ℕ) (hd : 0 < δ) (v : Velocity) :
    kernel n δ v ∈ Icc (0:ℝ) (scale n δ) :=
  ⟨mul_nonneg (scale_pos _ hd).le (core_range _ _).1,
    mul_le_of_le_one_right (scale_pos _ hd).le (core_range _ _).2⟩

theorem kernel_zero (n : ℕ) (hd : 0 < δ) (hv : δ ≤ ‖v‖) : kernel n δ v = 0 := by
  have he : 1 ≤ ‖δ⁻¹ • v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ δ⁻¹),le_inv_mul_iff₀ hd,mul_one]
    exact hv
  rw [kernel,core_zero n he,mul_zero]

theorem kernel_int (n : ℕ) (hd : 0 < δ) : Integrable (kernel n δ) :=
  ((core_int n).comp_smul (inv_ne_zero hd.ne')).const_mul _

theorem kernel_mass (n : ℕ) (hd : 0 < δ) : (∫ v, kernel n δ v) = 1 := by
  rw [show kernel n δ = fun v => scale n δ * core n (δ⁻¹ • v) from rfl,integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (core n) _ (hR := (inv_pos.mpr hd).le),
    smul_eq_mul]
  have ha := area_pos n
  simp only [Velocity,finrank_euclideanSpace_fin,inv_pow,inv_inv]
  exact inv_mul_cancel₀ (mul_pos (pow_pos hd _) ha).ne'

theorem bump_lip :
    ∃ J > (0:ℝ), ∀ v w : Velocity, |bump v - bump w| ≤ J * ‖v-w‖ := by
  have h : ContDiff ℝ 1 (bump : Velocity → ℝ) := bump.contDiff
  obtain ⟨J,hJ⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (h.continuous_fderiv le_rfl)
  refine ⟨1+|J|,by positivity,fun v w => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.differentiable le_rfl x) (fun x _ =>
      (hJ x).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
      (mem_univ w) (mem_univ v)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
