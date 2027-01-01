import FengWangKac.BoltzmannGradientSumSum

/-! # Uniform finite sums of the gradient comparison integrals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace GradientSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Comparison Comparison.GradientChaos
open Sharp.Sobolev hiding radius_pos
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}
variable {G : Velocity → Velocity} {z : ℝ}

open PolynomialLimit WeightedEndpoint

def prices (γ σ : ℝ) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, dy i^σ * GradientChaos.price γ (dy i) (u t)

theorem prices_bound (hl : S.Limit φ u) (ht : 0 ≤ t) (hn : 0 < ν₀)
    (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) (he : γ = -(2*p))
    (h₁ : ∀ X₀ n, Expected volume (stack (u t) p ν₀ X₀ n) B)
    (h₂ : Expected volume (ScorePower.physical 0 ν₀ u t) M) (n : ℕ) :
    prices γ (-2-γ-ν₀) u n t ≤ 2 * (B + ScaleSum.price p ν₀ * M) := by
  choose X₀ h using choose_center γ (u t)
  have h₀ := charge_sum hl ht hn hp hu he h₁ h₂ X₀ n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ zero_le_two)
  rw [Finset.mul_sum,prices,show -2-γ-ν₀ = 2*p-2-ν₀ by linarith]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (h i) (Real.rpow_nonneg (MassTime.radius_pos i).le _)).trans_eq
      (mul_left_comm _ _ _)

theorem integrated (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ C > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t → ∀ n,
      Expected (volume.restrict (Ioc s t)) (prices γ (-2-γ-ν₀) u n) (C*(1+(t-s))) := by
  let p := -γ/2
  have he : γ = -(2*p) := by unfold p; ring
  have hp : 2+ν₀ < 2*p := by linarith
  have hu : 2*p < 3 := by linarith only [he,S.soft.1]
  have hn := hb.exponent.1
  obtain ⟨B,hB,h⟩ := GradientSum.limit hl hb hp hu
  obtain ⟨M,hM,hm⟩ := ScorePower.slices 0 hl hb (by linarith)
  obtain ⟨K,hK,hk⟩ := UniformScore.major_intervals 0 S hb
  have hv := ScaleSum.price_pos hn hp hu
  let R := 2*(B+ScaleSum.price p ν₀*M)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R*K,by positivity,fun s t hs hst n => ?_⟩
  rw [mul_assoc]
  refine ((hk φ s t hs hst).scale hR.le).mono_ae ?_ ?_ ?_
  · exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (GradientChaos.measurable hl (radius_pos i))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t' ht'
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (MassTime.radius_pos i).le _)
      (GradientChaos.price_nn hl (hs.trans ht'.1.le) (MassTime.radius_pos i))
  have h₀ := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hs)
    (le_refl (volume : Measure ℝ))) (finite_cost 21 S φ (hs.trans hst))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h₀,hm s t hs hst] with y hy hd hx
  have ht := hs.trans_lt hy.1
  refine (prices_bound hl ht.le hn hp hu he (h y ht hd) hx n).trans_eq ?_
  unfold R
  ring

end GradientSum
end FengWangKac.Boltzmann.Continuation.Viscosity
