import FengWangKac.BoltzmannLandingPairs

/-! # A nonnegative budget for collisions entering a coarse target -/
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

def farWeight (f : Velocity → ℝ) (x : Velocity) (R κ : ℝ) (p : Pair) :=
  block f x R p.1 * LocalMass.Interior.cut f x κ R p.2

theorem farWeight_nonneg (hf : Density f) (x : Velocity) (R κ : ℝ) (p : Pair) :
    0 ≤ farWeight f x R κ p := mul_nonneg (block_nonneg hf _ _ _) (cut_nn hf _ _ _ _)

theorem far_expected (hf : Density f) (hk : 0 < κ) (hR : 0 < R) (x : Velocity) :
    Expected volume (farWeight f x R κ) (pressure f R κ x * mass f x R) := by
  have hi := cut_int hf hk hR x
  have hj := (block_expected hf x R).integrable
  rw [Measure.volume_eq_prod]
  refine ⟨hj.mul_prod hi,?_⟩
  unfold farWeight
  rw [integral_prod_mul,mul_comm,block,integral_indicator measurableSet_closedBall]
  exact le_rfl

def bill (b : Angular) (γ G ν₀ κ : ℝ) (f : Velocity → ℝ) (x : Velocity)
    (R q : ℝ) (p : Pair) :=
  tested b γ (CapMass.cap R) f x p + G/q * localWeight f x R (2*R) (-(γ+1)) p +
    G*q^(-ν₀)*2^κ * farWeight f x R κ p

theorem exterior (hg : Charges b ν₀ G) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hR : 0 < R) (hq : 0 < q) (hq' : q ≤ R)
    (hf : Density f) (hv : p.1 ∈ closedBall x R) (hw : p.2 ∉ closedBall p.1 (2*R)) :
    product f f p * (arrival b γ x R q p - effect b γ (CapMass.cap R) x p) ≤
      G*q^(-ν₀)*2^κ * farWeight f x R κ p := by
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev,not_le] at hw
  change 2*R < spd p at hw
  have hd : 0 < spd p := by linarith
  have h₁ : max R ‖p.2-x‖ ≤ 2*spd p := by
    rw [mem_closedBall,dist_eq_norm] at hv
    apply max_le (by linarith)
    have h₀ := norm_sub_le_norm_sub_add_norm_sub p.2 p.1 x
    rw [norm_sub_rev p.2 p.1] at h₀
    change _ ≤ spd p + _ at h₀
    linarith
  have h₂ : spd p ^ (γ+ν₀) ≤ 2^κ * (max R ‖p.2-x‖)^(-κ) := by
    have hi := Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_left hR) h₁ (neg_nonpos.mpr hk.le)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_mul_le_iff₀ (by positivity),
      show spd p ^ (-κ) = spd p ^ (γ+ν₀) by rw [he,neg_neg]] at hi
    exact hi
  have hG := zero_le_one.trans hg.size
  refine (mul_le_mul_of_nonneg_left ((far_loss hg hR hq hq' hd x γ).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (show 0 ≤ product f f p from
      mul_nonneg (hf.nonneg _) (hf.nonneg _))).trans_eq ?_
  rw [product,farWeight,block,indicator_of_mem hv,LocalMass.Interior.cut]
  ring

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
