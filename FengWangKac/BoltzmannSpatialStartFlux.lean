import FengWangKac.BoltzmannSpatialStartCost

/-! # A bound on the derivative of any individual cap observable -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialStart
open Fisher Fisher.Temporal Appendix.ClassicalUpgrade Comparison
open Fisher.LocalCap
open Fluctuation TimeScore

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}

open CapMass

def cost (b : Angular) (K γ₀ a : ℝ) :=
  1 + 2/a*((1+expense K γ₀)*Appendix.ClassicalUpgrade.moment b)

theorem cost_pos (h₀ : VerySoft γ₀) (hb : FirstMoment b) (hK : 1 ≤ K) (ha : 0 < a) :
    0 < cost b K γ₀ a := by
  have := hb.nonneg
  have := expense_pos h₀ hK
  unfold cost
  positivity

theorem flux_bound (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (ht : 0 ≤ t) (h₀ : VerySoft γ₀) (hle : γ₀ ≤ γ)
    (hK : 1 ≤ K) (hg : Growth (u t) 0 K 2) (ha : 0 < a) (hr : a ≤ r) (x : Velocity) :
    sample (CapMass.cap r) (flux b γ (u t)) x ≤ cost b K γ₀ a := by
  have hr' := ha.trans_le hr
  have hf := hl.density t ht
  have hi := CapMass.test_int hl hb hν ht hr' x
  have hd := displacement_estimate hf S.soft h₀ hle hg hK (firstMoment hb hν)
  rw [flux_test hi (hl.difference_integrable ht) hr']
  refine (integral_mono hi (hd.integrable.const_mul (2/a)) ?_).trans ?_
  · intro e
    have h₁ : 0 ≤ product (u t) (u t) e.1 := mul_nonneg (hf.nonneg _) (hf.nonneg _)
    refine (le_abs_self _).trans ?_
    rw [CapMass.test,abs_mul,abs_of_nonneg h₁]
    have he := (probe_cap hr').lip ((after e).1-x) ((before e).1-x)
    rw [sub_sub_sub_cancel_right,norm_sub_rev] at he
    refine (mul_le_mul_of_nonneg_left he h₁).trans ?_
    refine le_trans (b := 2/r * Comparison.displacement (u t) e)
      (le_of_eq (by unfold Comparison.displacement before; ring)) ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two ha hr)
      (displacement_nn hf _)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hd.le (by positivity : 0 ≤ 2/a)).trans
    (le_add_of_nonneg_left zero_le_one)

end SpatialStart
end FengWangKac.Boltzmann.Continuation.Viscosity
