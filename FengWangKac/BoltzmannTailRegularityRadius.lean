import FengWangKac.BoltzmannTailRegularityGain
import FengWangKac.BoltzmannTailRegularitySmoothing

/-! # A uniform two-sided regular interval from a finite range of spatial tests -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open CapMass
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

open Superlevel

/-- At a positive time bounded away from zero, a bound on the cap masses at
radii between a fixed cutoff and one suffices. The cutoff and the resulting
two-sided interval are independent of the observation time. -/
theorem one_radius (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hτ : 0 < τ) (hK : 1 ≤ K) (hm : κ < m) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ d > (0:ℝ), ∃ M > (0:ℝ), ∀ T ≥ τ,
      Growth (u T) a K m →
      0 ≤ T-d ∧ ∀ t ∈ Icc (T-d) (T+d), ∀ᵐ v ∂volume, u t v ≤ M := by
  obtain ⟨j,hj,hj'⟩ := exists_between (show -γ < 3 by linarith [S.soft.1])
  have h : j ∈ Ioo κ 3 := ⟨by linarith [hb.exponent.1],hj'⟩
  filter_upwards [gain hl hb he hk hτ hK hm h] with a ha
  obtain ⟨d,hd,hd'⟩ := ha
  have hp := CapMass.budget_pos (le_max_right (a^j)⁻¹ 1) hj
  obtain ⟨M,hM,hh⟩ := smoothing hl hb (half_pos hd) hp.le
  let B := speedFactor b γ f * M^(-2-γ)
  have hB : 0 < B := mul_pos (speed_pos _ _ _) (Real.rpow_pos_of_pos hM _)
  let δ := min (d/2) B⁻¹
  have hδ := min_le_left (d/2) B⁻¹
  refine ⟨δ,lt_min (half_pos hd) (inv_pos.mpr hB),2*M,by positivity,fun T hT ht => ?_⟩
  obtain ⟨hs,hw⟩ := hd' T hT ht
  have hh' := hh (T-d) T hs
    (fun y hy => loss_bound (hl.density y (hs.trans hy.1)) S.soft hj (hw y hy))
  refine ⟨by unfold δ; linarith only [hd,hs,hδ],fun t hy => ?_⟩
  rcases le_total t T with h'|h'
  · refine (hh' t ⟨?_,h'⟩).mono fun _ hv => hv.trans (by linarith)
    unfold δ at hy
    linarith only [hy.1,hδ]
  have ht' := hh' T (right_mem_Icc.mpr (by linarith))
  refine propagate hl (hτ.le.trans hT) h' hM ht' ?_
  change B * (t-T) ≤ 1
  rw [← le_div_iff₀' hB,one_div]
  exact (sub_le_iff_le_add'.mpr hy.2).trans (min_le_right _ _)

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
