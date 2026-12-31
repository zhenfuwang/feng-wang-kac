import FengWangKac.BoltzmannHSLwvOne

/-! # Quadratic localization of a smooth density without dividing by it -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

open Appendix Fisher Fisher.LocalCap
variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}

def unitBump : ContDiffBump (0 : Velocity) := ⟨1,2,by norm_num,by norm_num⟩

def crop (m : ℕ) (v : Velocity) := unitBump (scale m • v)

theorem crop_smooth (m : ℕ) : ContDiff ℝ 2 (crop m) :=
  unitBump.contDiff.comp (contDiff_const.smul contDiff_id)

theorem crop_compact (m : ℕ) : HasCompactSupport (crop m) :=
  unitBump.hasCompactSupport.comp_smul (c := scale m) (scale_pos m).ne'

theorem crop_range (m : ℕ) (v : Velocity) : crop m v ∈ Icc 0 1 :=
  ⟨unitBump.nonneg,unitBump.le_one⟩

theorem crop_eventually (v : Velocity) : ∀ᶠ m in atTop, crop m v = 1 := by
  have h : Tendsto (fun m => scale m • v) atTop (𝓝 (0:Velocity)) := by
    simpa only [scale,zero_smul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const v
  filter_upwards [h.eventually (Metric.closedBall_mem_nhds (0:Velocity) unitBump.rIn_pos)] with m hm
  exact unitBump.one_of_mem_closedBall hm

theorem crop_derivative : ∃ K ≥ (0:ℝ), ∀ m v z, ‖fderiv ℝ (crop m) v z‖ ≤ K * ‖z‖ := by
  obtain ⟨K,hK⟩ := test_bound unitBump.contDiff unitBump.hasCompactSupport
  refine ⟨K,hK.nonneg,fun m v z => ?_⟩
  let g : Velocity →L[ℝ] Velocity := scale m • ContinuousLinearMap.id ℝ _
  change ‖fderiv ℝ (unitBump ∘ g) v z‖ ≤ _
  rw [fderiv_comp v (hK.smooth.differentiable (by norm_num) _) (g.differentiable _),g.fderiv,
    ContinuousLinearMap.comp_apply]
  refine ((fderiv ℝ unitBump (g v)).le_opNorm _).trans (mul_le_mul (hK.first _)
    ?_ (norm_nonneg _) hK.nonneg)
  change ‖scale m • z‖ ≤ ‖z‖
  rw [norm_smul,Real.norm_of_nonneg (scale_pos m).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (by simp) (by positivity))

def localize (m : ℕ) (f : Velocity → ℝ) (v : Velocity) := crop m v * crop m v * f v

theorem localize_smooth (hg : ContDiff ℝ 2 g₁) (m : ℕ) : ContDiff ℝ 2 (localize m g₁) :=
  ((crop_smooth m).mul (crop_smooth m)).mul hg

theorem localize_compact (m : ℕ) (g : Velocity → ℝ) : HasCompactSupport (localize m g) :=
  (crop_compact m).mul_right.mul_right

theorem localize_range (hg : ∀ v, 0 ≤ g₁ v) (m : ℕ) (v : Velocity) :
    localize m g₁ v ∈ Icc 0 (g₁ v) := by
  have h := crop_range m v
  exact ⟨mul_nonneg (mul_nonneg h.1 h.1) (hg _),
    mul_le_of_le_one_left (hg _) ((mul_le_of_le_one_left h.1 h.2).trans h.2)⟩

theorem localize_budget (hg : ContDiff ℝ 2 g₁) (hn : ∀ v, 0 ≤ g₁ v)
    (hj : ∀ v z, 2 * fderiv ℝ g₁ v z ≤ ‖z‖^2 * g₁ v + j₁ v) (m : ℕ)
    (hK : ∀ v z, ‖fderiv ℝ (crop m) v z‖ ≤ K * ‖z‖) (v z : Velocity) :
    2 * fderiv ℝ (localize m g₁) v z ≤
      ‖z‖^2 * localize m g₁ v + (2*j₁ v + 8*K^2*g₁ v) := by
  have hc := crop_range m v
  have h₁ := hj v ((2:ℝ)⁻¹ • z)
  rw [map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg (by norm_num)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (crop m v))
  have h₃ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hK v z))
  have h₄ : 4 * crop m v * fderiv ℝ (crop m) v z ≤
      (crop m v)^2 * ‖z‖^2 / 2 + 8*K^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hc.1,sq_nonneg (crop m v * ‖z‖ - 4*K)]
  have h₅ : 0 ≤ j₁ v := by simpa using hj v 0
  have h₆ := mul_le_mul_of_nonneg_right ((sq_le_one_iff_abs_le_one _).mpr
    ((abs_of_nonneg hc.1).trans_le hc.2)) h₅
  have h₇ := (crop_smooth m).differentiable (by norm_num) v
  have hd := ((h₇.hasFDerivAt.mul h₇.hasFDerivAt).mul
    (hg.differentiable (by norm_num) v).hasFDerivAt).fderiv
  rw [show localize m g₁ = crop m * crop m * g₁ from rfl,hd]
  simp only [Pi.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  linarith only [h₂,h₆,mul_le_mul_of_nonneg_right h₄ (hn v)]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
