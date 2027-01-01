import FengWangKac.BoltzmannSpatialBend

/-! # Interpolating the near Hölder estimate with the outer Fisher estimate -/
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
open Comparison

theorem distant (hd : Density f) (hq : q ≤ 0) (hρ : 0 < ρ) (w : Velocity) :
    Expected volume (rimPower q ρ f w) (ρ^q) := by
  have hu : Expected volume f 1 := ⟨hd.integrable,hd.mass.le⟩
  have hh : Expected volume (Comparison.potential 0 f w) 1 := by
    unfold Comparison.potential
    simpa only [Real.rpow_zero,one_mul] using expectedReflection hu w
  simpa only [sub_zero,mul_one] using rimPower_pre hd hh hq hρ

theorem split (hl : S.Limit φ u) (ht : 0 ≤ t) (hg : Bound g M δ)
    (he : u t =ᵐ[volume] g) (hd : 0 ≤ δ) (hs : FoldAngle s) (hρ : 0 < ρ)
    (w : Velocity) :
    Expected (spinLaw γ) (Comparison.bend (u t) w s)
      (M*(s*ρ)^δ * (Morrey.price γ * ρ^(3+γ)) +
        4*(Fisher.information f+(ρ/2)^(2*γ+2))*s) := by
  have hM := (hg.1 0).1.trans (hg.1 0).2
  have hp := hs.1
  have hf := hl.density _ ht
  have hi := (inside_cost S.soft hρ).scale (by positivity : 0 ≤ M*(s*ρ)^δ)
  have hj := rimBend_limit hl ht
    (distant hf (by linarith [S.soft.2] : 2*γ+2 ≤ 0) (half_pos hρ) w) hρ hs zero_lt_one
  rw [one_mul,inv_one,one_mul] at hj
  refine (hi.add hj).mono_ae (Comparison.bend_meas hf.measurable w s)
    (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [bend_congr he hs γ w] with J hJ
  unfold rimBend
  rw [hJ]
  exact small_bend hg hd hs hρ w J

def load (γ δ a I M s : ℝ) :=
  (M*Morrey.price γ)*s^((1+a)*δ+a*(3+γ)) +
    (4*I*s + (4*(1/2:ℝ)^(2*γ+2))*s^(a*(2*γ+2)+1))

theorem split_cost (hl : S.Limit φ u) (ht : 0 ≤ t) (hg : Bound g M δ)
    (he : u t =ᵐ[volume] g) (hd : 0 ≤ δ) (hs : FoldAngle s) (a : ℝ) (w : Velocity) :
    Expected (spinLaw γ) (Comparison.bend (u t) w s)
      (load γ δ a (Fisher.information f) M s) := by
  have hp := hs.1
  refine (split hl ht hg he hd hs (by positivity : 0 < s^a) w).trans (le_of_eq ?_)
  rw [load,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one,Real.rpow_mul hp.le,
    Real.rpow_mul hp.le,Real.rpow_mul hp.le,Real.rpow_add hp,Real.rpow_one,
    show s^a/2 = (1/2:ℝ)*s^a by ring,Real.mul_rpow (by norm_num : 0 ≤ (1/2:ℝ)) (by positivity : 0 ≤ s^a)]
  ring

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
