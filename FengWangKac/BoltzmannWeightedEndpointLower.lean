import FengWangKac.BoltzmannWeightedEndpointScheme
import FengWangKac.BoltzmannHSEabLower

/-! # Lower semicontinuity for the weighted singular gradients and densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedEndpoint

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
open Fisher.LocalCap
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open PolynomialLimit
variable {x : Velocity}
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

def halfWeight (x : Velocity) (α : ℝ) (v : Velocity) :=
  √(bracket v^j₀ * ‖v-x‖^(-α))

def gradientCost (G : Velocity → Velocity) (x : Velocity) (α : ℝ) :=
  potential j₀ (fun v => ‖G v‖^2) x α

theorem halfWeight_scaled (x : Velocity) (α : ℝ) (G : Velocity → Velocity) (v : Velocity) :
    ‖(halfWeight j₀ x α • G) v‖^2 = gradientCost j₀ G x α v := by
  change ‖halfWeight j₀ x α v • G v‖^2 = _
  have hp := bracket_pos v
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,halfWeight,Real.sq_sqrt
    (by positivity : 0 ≤ bracket v^j₀ * ‖v-x‖^(-α)),gradientCost,Nested.Endpoint.Polynomial.potential]
  ring

theorem weighted_pos (x : Velocity) (α : ℝ) (G : Velocity → Velocity) (v : Velocity) :
    0 ≤ gradientCost j₀ G x α v :=
  (halfWeight_scaled j₀ x α G v) ▸ sq_nonneg _

theorem varying_weight (x : Velocity) (α : ℝ) :
    Varying volume (fun _ => halfWeight j₀ x α) (halfWeight j₀ x α) := by
  have hm : Measurable (halfWeight j₀ x α) := by unfold halfWeight bracket; fun_prop
  exact ⟨fun _ => hm,hm,ae_of_all _ fun _ => tendsto_const_nhds⟩

theorem gradient_lsc {G : Velocity → Velocity}
    (h : S.Limit φ u) (ht : 0 ≤ t) (hg : SobolevSlice (u t) G)
    (hK : 0 ≤ K)
    (hh : ∃ᶠ n in atTop, Expected volume (gradientCost j₀ (S.gradients φ t n) x α) K) :
    Expected volume (gradientCost j₀ G x α) K := by
  have hm : Measurable (gradientCost j₀ G x α) := by
    exact potential_meas j₀ (hg.measurable.norm.pow_const (2:ℕ)) _ _
  let L := (atTop : Filter ℕ) ⊓ principal
    {n | Expected volume (gradientCost j₀ (S.gradients φ t n) x α) K}
  haveI : L.NeBot := frequently_iff_neBot.mp hh
  let 𝒰 := Ultrafilter.of L
  have hu : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le L).trans inf_le_left
  have hv : (𝒰 : Filter ℕ) ≤ principal
      {n | Expected volume (gradientCost j₀ (S.gradients φ t n) x α) K} :=
    (Ultrafilter.of_le L).trans inf_le_right
  have hp (v : Velocity) : |halfWeight j₀ x α v| ≤ halfWeight j₀ x α v :=
    (abs_of_nonneg (Real.sqrt_nonneg _)).le
  have hr := (h.weak_gradient ht hg hu).reduce_scale hu
    (varying_weight j₀ x α) (varying_weight j₀ x α) (fun _ => hp) hp
  refine expected_extended hm (weighted_pos j₀ x α G) hK ?_
  rw [show (∫⁻ v, ENNReal.ofReal (gradientCost j₀ G x α v)) =
      squareIntegral volume (halfWeight j₀ x α • G) by simp only [squareIntegral,halfWeight_scaled j₀]]
  apply hr.lower
  filter_upwards [le_principal_iff.mp hv] with n hn
  simp only [squareIntegral,halfWeight_scaled j₀]
  exact extended_expected (weighted_pos j₀ _ _ _) hn

theorem mass_lsc (h : S.Limit φ u) (ht : 0 ≤ t)
    (hi : ∀ n, Integrable (potential j₀ (S.path (φ n) t) x α))
    (hh : ∃ᶠ n in atTop, Expected volume (potential j₀ (S.path (φ n) t) x α) K) :
    Expected volume (potential j₀ (u t) x α) K := by
  refine expected_frequently hi (fun n => ae_of_all _ fun v => mul_nonneg
    (mul_nonneg (pow_nonneg (bracket_pos v).le j₀) ((S.positive _ ht).pos v).le) (Real.rpow_nonneg (norm_nonneg _) _)) ?_ (hh.mono fun _ h => h.le)
  filter_upwards [h.pointwise t ht] with v hv
  exact (hv.const_mul _).mul_const _

end WeightedEndpoint
end Continuation.Viscosity
end FengWangKac.Boltzmann
