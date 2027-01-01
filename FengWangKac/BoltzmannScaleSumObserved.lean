import FengWangKac.BoltzmannScaleSumDiscount

/-! # Controlling moving terminal costs by the concentration of a time measure -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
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

/-- A bound on the measure of each interval of the specified length. The
centers do not have to be regular times. -/
def Growth (μ : Measure ℝ) (ν₀ σ H C : ℝ) (W : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ s : ℝ, W i * μ.real (Ico s (s+H*dy i^ν₀)) ≤ C*dy i^σ

def observed (u : ℝ → Velocity → ℝ) (γ j ν₀ H U : ℝ) (W : ℕ → ℝ) (i : ℕ) (T : ℝ) :=
  W i * window (Accumulated.charge u γ j i) U (H*dy i^ν₀) T

theorem observed_nn (hl : S.Limit φ u) (hj : 0 < j) (hW : ∀ i, 0 ≤ W i) (i : ℕ)
    (T : ℝ) : 0 ≤ observed u γ j ν₀ H U W i T :=
  mul_nonneg (hW i) (window_nn (charge_nn hl hj _) _ _ _)

theorem observed_eq (ht : T ∈ Ioc (0:ℝ) U) (hH : 0 < H) (i : ℕ) :
    observed u γ j ν₀ H U W i T = W i * Accumulated.cost u γ j ν₀ T H i := by
  rw [observed,window_eq ht (mul_pos hH (Real.rpow_pos_of_pos (radius_pos _) _))]
  rfl

theorem observed_budget [IsFiniteMeasure μ] (hl : S.Limit φ u) (hj : 0 < j)
    (hu : 0 ≤ U) (hW : ∀ i, 0 < W i) (hμ : Growth μ ν₀ σ H C W) (i : ℕ) :
    Expected μ (observed u γ j ν₀ H U W i) (C * integralAt u (σ+γ) j 0 U i) := by
  have hi := hW i
  have hh : ∀ s, μ.real (Ico s (s+H*dy i^ν₀)) ≤ C*dy i^σ / W i :=
    fun s => (le_div_iff₀' hi).mpr (hμ i s)
  refine ((window_expected (charge_cont (α := γ) hl hj i) (charge_nn hl hj i)
    hh U).scale hi.le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hi.ne',integralAt,intervalIntegral.integral_of_le hu,
    mul_assoc,← integral_const_mul]
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  unfold Accumulated.charge
  rw [Real.rpow_add (radius_pos _),mul_assoc]

theorem observed_summable [IsFiniteMeasure μ] (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ht : ν₀ < 1) (hj : 0 < j)
    (hu : 0 ≤ U) (hW : ∀ i, 0 < W i) (hμ : Growth μ ν₀ (-2-γ-ν₀) H C W) :
    ∀ᵐ T ∂μ, Summable (fun i => observed u γ j ν₀ H U W i T) := by
  refine summable_ae (observed_budget hl hj hu hW hμ) (observed_nn hl hj (fun i => (hW i).le)) ?_
  rw [show -2-γ-ν₀+γ = -(2+ν₀) by ring]
  exact (summable hl hb ht hj le_rfl hu).mul_left C

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
