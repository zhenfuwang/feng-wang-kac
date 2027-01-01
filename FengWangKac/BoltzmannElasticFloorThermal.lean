import FengWangKac.BoltzmannElasticFloorPortion
import FengWangKac.BoltzmannHSLlEntropy

/-! # A uniform collision reserve from proximity in total variation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
namespace Portion

open Relaxation

theorem occupied (hf : Density f) (hg : Integrable g) (hκ : 0 < κ)
    (hh : ∀ v, ‖v‖ ≤ 10 → 2*κ ≤ g v)
    (hd : velocityL1 f g ≤ κ*(π*4/3*(1/2:ℝ)^3/2)) : Reservoir f κ := by
  intro x
  have hm := good_meas hf κ x
  have h₀ : Integrable ((background x).indicator (fun _ => κ)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have h₁ : Integrable ((good f κ x).indicator (fun _ => κ)) :=
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left
      (measure_closedBall_lt_top (x := center x) (r := 1/2)).ne)).integrable_indicator hm
  have hi := (hf.integrable.sub' hg).abs
  have he : (∫ w, (background x).indicator (fun _ => κ) w) ≤
      ∫ w, (good f κ x).indicator (fun _ => κ) w + |f w-g w| := by
    refine integral_mono h₀ (h₁.add hi) ?_
    intro w
    change (background x).indicator (fun _ => κ) w ≤
      (good f κ x).indicator (fun _ => κ) w + |f w-g w|
    by_cases hw : w ∈ good f κ x
    · rw [indicator_of_mem hw,indicator_of_mem hw.1]
      exact le_add_of_nonneg_right (abs_nonneg _)
    rw [indicator_of_notMem hw,zero_add]
    by_cases hb : w ∈ background x
    · rw [indicator_of_mem hb]
      have hm' : f w < κ := lt_of_not_ge (fun h => hw ⟨hb,h⟩)
      linarith only [hm',hh w (background_geometry hb).1,neg_le_abs (f w-g w)]
    rw [indicator_of_notMem hb]
    exact abs_nonneg _
  rw [integral_add h₁ hi,integral_indicator (show MeasurableSet (background x)
    from measurableSet_closedBall),integral_indicator hm,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,background,volume_velocity_ball _ (by norm_num)] at he
  unfold velocityL1 at hd
  exact le_of_mul_le_mul_right (by linarith only [he,hd]) hκ

theorem thermal_reserve (hT : 0 < τ) (w : Velocity) :
    ∃ κ > (0:ℝ), ∃ δ > (0:ℝ), ∀ {f : Velocity → ℝ}, Density f →
      velocityL1 f (thermal τ w) ≤ δ → Reservoir f κ := by
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:Velocity) 10).exists_isMinOn
    (nonempty_closedBall.mpr (by norm_num)) (continuous_thermal τ w).continuousOn
  let κ := thermal τ w y / 2
  have hk : 0 < κ := half_pos ((thermal_density hT w).pos y)
  refine ⟨κ,hk,κ*(π*4/3*(1/2:ℝ)^3/2),by positivity,
    fun {f} hf => occupied hf (thermal_density hT w).integrable hk ?_⟩
  intro v hv
  rw [show 2*κ = thermal τ w y by unfold κ; ring]
  exact hy (show v ∈ closedBall (0:Velocity) 10 by simpa using hv)

end Portion
end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
