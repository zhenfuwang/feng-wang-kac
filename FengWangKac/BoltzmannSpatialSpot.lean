import FengWangKac.BoltzmannSpatialOrbit

/-! # A compactly supported positive part of the partner law -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

def spot (x y : Velocity) := cone (1/2) (x-Frozen.center x-y)

def core := area (1/2)

theorem core_pos : 0 < core := area_pos (by norm_num)

theorem spot_cont (x : Velocity) : Continuous (spot x) :=
  (probe_cone (r := 1/2) (by norm_num)).cont.comp (continuous_const.sub continuous_id)

theorem spot_range (x y : Velocity) : spot x y ∈ Icc (0:ℝ) 1 :=
  cone_mem (by norm_num) _

theorem spot_lip (x y z : Velocity) : |spot x y-spot x z| ≤ 2*‖y-z‖ := by
  refine (cone_lip (r := 1/2) (by norm_num) _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  ring

theorem spot_int (x : Velocity) : Integrable (spot x) :=
  (integrable_comp_sub_left _ (x-Frozen.center x)).mpr (cone_integrable (by norm_num))

theorem spot_mass (x : Velocity) : (∫ z, spot x z) = core :=
  integral_sub_left_eq_self (cone (1/2)) volume (x-Frozen.center x)

theorem spot_ne (hy : spot x y ≠ 0) : x-y ∈ Frozen.background x := by
  rw [Frozen.background,mem_closedBall,dist_eq_norm,show x-y-Frozen.center x =
    x-Frozen.center x-y by abel]
  exact le_of_not_gt fun hh => hy (cone_zero (by norm_num) hh.le)

theorem spot_zero (hy : 8*(1+‖x‖) < ‖y‖) : spot x y = 0 := by
  by_contra hn
  have he := (Frozen.background_geometry (spot_ne hn)).2.2
  rw [sub_sub_cancel] at he
  exact hy.not_ge he

theorem spot_weight (hd : Density f) (hc : 0 < c) (hl : ∀ w, ‖w‖ ≤ 10 → c ≤ f w)
    (hγ : VerySoft γ) (x : Velocity) (J : Spin) :
    c/(8*(1+‖x‖))^3 * spot x (spoke J 0) ≤ |J.1|^γ * f (partner x J) := by
  by_cases hz : spot x (spoke J 0) = 0
  · rw [hz,mul_zero]
    exact mul_nonneg (by positivity) (hd.nonneg _)
  refine (mul_le_of_le_one_right (by positivity) (spot_range _ _).2).trans ?_
  have hh := Frozen.background_weight (f := f) (spot_ne hz) rfl hc hγ (hl _)
  rw [sub_sub_cancel,spoke_norm,mul_comm (f _)] at hh
  exact hh

def shadow (x : Velocity) (e : Direction) := layer (spot x) e

theorem shadow_lip (x : Velocity) (e : Direction) (y z : Velocity) :
    |shadow x e y - shadow x e z| ≤ 18*‖y-z‖ :=
  layer_lip (spot_cont x) (spot_lip x) e y z

theorem shadow_cont (x : Velocity) (e : Direction) : Continuous (shadow x e) :=
  layer_cont (spot_cont x) (spot_lip x) e

theorem shadow_zero (hy : 8*(1+‖x‖) < ‖y‖) (e : Direction) : shadow x e y = 0 := by
  unfold shadow layer average
  refine (integral_eq_zero_of_ae (ae_of_all _ fun A => ?_))
  exact spot_zero (by simpa [norm_smul,speed,relative] using hy)

theorem shadow_int (x : Velocity) (e : Direction) : Integrable (shadow x e) := by
  let R := 8*(1+‖x‖)
  have hi : IntegrableOn (shadow x e) (closedBall (0:Velocity) R) :=
    (shadow_cont x e).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Velocity) R)
  refine (hi.integrable_indicator measurableSet_closedBall).congr (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ closedBall (0:Velocity) R
  · exact indicator_of_mem hy _
  rw [indicator_of_notMem hy]
  rw [mem_closedBall,dist_zero_right] at hy
  exact (shadow_zero (lt_of_not_ge hy) e).symm

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
