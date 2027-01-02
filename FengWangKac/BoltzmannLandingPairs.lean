import FengWangKac.BoltzmannLandingLoss
import FengWangKac.BoltzmannHSEkProduct

/-! # A localized two-particle estimate for truncated kinetic singularities -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

def block (f : Velocity → ℝ) (x : Velocity) (R : ℝ) :=
  (closedBall x R).indicator f

def mass (f : Velocity → ℝ) (x : Velocity) (R : ℝ) :=
  ∫ v in closedBall x R, f v

def localWeight (f : Velocity → ℝ) (x : Velocity) (R U μ : ℝ) (p : Pair) :=
  block f x R p.1 * block (LocalMass.Interior.kernel f p.1 μ) p.1 U p.2

theorem block_nonneg (hf : Density f) (x : Velocity) (R : ℝ) (v : Velocity) :
    0 ≤ block f x R v := indicator_nonneg (fun _ _ => hf.nonneg _) _

theorem block_expected (hf : Density f) (x : Velocity) (R : ℝ) :
    Expected volume (block f x R) (mass f x R) :=
  ⟨hf.integrable.indicator measurableSet_closedBall,
    (integral_indicator measurableSet_closedBall).le⟩

theorem localWeight_nonneg (hf : Density f) (x : Velocity) (R U μ : ℝ) (p : Pair) :
    0 ≤ localWeight f x R U μ p :=
  mul_nonneg (block_nonneg hf _ _ _) (indicator_nonneg (fun _ _ => kernel_nn hf _ _ _) _)

theorem localWeight_meas (hf : Density f) (x : Velocity) (R U μ : ℝ) :
    Measurable (localWeight f x R U μ) := by
  have hm : Measurable (fun p : Pair => ‖p.2-p.1‖) := (measurable_snd.sub measurable_fst).norm
  have hs : MeasurableSet {p : Pair | ‖p.2-p.1‖ ≤ U} := measurableSet_le hm measurable_const
  have he : localWeight f x R U μ = fun p : Pair =>
      block f x R p.1 * {p : Pair | ‖p.2-p.1‖ ≤ U}.indicator
        (fun p => f p.2 * ‖p.2-p.1‖^(-μ)) p := by
    funext p
    simp only [localWeight,block,LocalMass.Interior.kernel,indicator,mem_closedBall,dist_eq_norm,
      mem_setOf_eq]
  rw [he]
  exact ((hf.measurable.indicator measurableSet_closedBall).comp measurable_fst).mul
    (((hf.measurable.comp measurable_snd).mul (hm.pow_const _)).indicator hs)

theorem pair_expected (h : Mass f κ K) (hμ : 0 < μ) (hk : μ < κ)
    (hU : 0 < U) (x : Velocity) (R : ℝ) :
    Expected volume (localWeight f x R U μ)
      ((invCost K κ μ * U^(κ-μ)) * mass f x R) := by
  have hf := h.density
  have hi := invCost_nn h.pos.le hk
  rw [Measure.volume_eq_prod]
  refine Fisher.Temporal.joint (localWeight_meas hf _ _ _ _) (localWeight_nonneg hf _ _ _ _)
    ((block_expected hf x R).scale (by positivity)) (ae_of_all _ fun v => ?_)
  have hg : BallGrowth f v 0 K κ := fun r hr _ => h.ball r hr v
  have hv := hg.inside hf h.pos.le hμ hk hU
  have hw : Expected volume (block (LocalMass.Interior.kernel f v μ) v U)
      (invCost K κ μ * U^(κ-μ)) :=
    ⟨(integrable_indicator_iff measurableSet_closedBall).mpr hv.integrable,
      (integral_indicator measurableSet_closedBall).trans_le hv.le⟩
  rw [mul_comm]
  exact hw.scale (block_nonneg hf x R v)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
