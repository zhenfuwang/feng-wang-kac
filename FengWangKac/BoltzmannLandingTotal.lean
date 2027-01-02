import FengWangKac.BoltzmannLandingBudget

/-! # Charging large jumps to the mass derivative and pressure of a larger ball -/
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

theorem bill_covers (hg : Charges b ν₀ G) (hγ : VerySoft γ)
    (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hR : 0 < R) (hq : 0 < q) (hq' : q ≤ R)
    (hf : Density f) (x : Velocity) (p : Pair) :
    product f f p * arrival b γ x R q p ≤ bill b γ G ν₀ κ f x R q p := by
  have hG := zero_le_one.trans hg.size
  have hi : 0 ≤ G/q * localWeight f x R (2*R) (-(γ+1)) p :=
    mul_nonneg (by positivity) (localWeight_nonneg hf _ _ _ _ _)
  have hj : 0 ≤ G*q^(-ν₀)*2^κ * farWeight f x R κ p :=
    mul_nonneg (by positivity) (farWeight_nonneg hf _ _ _ _)
  have hp : 0 ≤ product f f p := mul_nonneg (hf.nonneg _) (hf.nonneg _)
  rw [bill,add_assoc,tested,← sub_le_iff_le_add',← mul_sub]
  by_cases hv : p.1 ∈ closedBall x R
  · by_cases hw : p.2 ∈ closedBall p.1 (2*R)
    · refine le_trans ?_ (le_add_of_nonneg_right hj)
      refine (mul_le_mul_of_nonneg_left (local_loss hg hγ hR hq hq' x p) hp).trans_eq ?_
      rw [localWeight,block,block,indicator_of_mem hv,indicator_of_mem hw,LocalMass.Interior.kernel,
        neg_neg,norm_sub_rev,product,Boltzmann.speed,relative]
      ring
    exact (exterior hg hk he hR hq hq' hf hv hw).trans (le_add_of_nonneg_left hi)
  rw [mem_closedBall,dist_eq_norm,not_le] at hv
  exact (mul_nonpos_of_nonneg_of_nonpos hp
    (sub_nonpos.mpr (outside hg hγ hR hq hv.le))).trans (add_nonneg hi hj)

theorem bill_nonneg (hg : Charges b ν₀ G) (hγ : VerySoft γ)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hR : 0 < R) (hq : 0 < q) (hq' : q ≤ R)
    (hf : Density f) (x : Velocity) (p : Pair) :
    0 ≤ bill b γ G ν₀ κ f x R q p :=
  (mul_nonneg (mul_nonneg (hf.nonneg _) (hf.nonneg _))
    (arrival_nonneg _ _ _ _ _ _)).trans (bill_covers hg hγ hk he hR hq hq' hf x p)

def rate (γ G ν₀ κ K R q P : ℝ) :=
  G/q*(invCost K κ (-(γ+1)) * (2*R)^(1-ν₀)) + G*q^(-ν₀)*2^κ*P

theorem bill_expected (hg : Charges b ν₀ G) (hγ : VerySoft γ)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1) (hR : 0 < R) (hq : 0 < q)
    (hm : Mass f κ K) (hi : Integrable (test f x R) (full b γ).law) :
    Expected volume (bill b γ G ν₀ κ f x R q)
      (CapMass.motion b γ f x R + rate γ G ν₀ κ K R q (pressure f R κ x)*mass f x R) := by
  have hG := zero_le_one.trans hg.size
  have h₁ : Expected volume (tested b γ (CapMass.cap R) f x) (CapMass.motion b γ f x R) := by
    refine ⟨secondary_int hi,?_⟩
    have hh := CapMass.drift_eq hi MeasurableSet.univ
    rw [CapMass.drift,setIntegral_univ,preimage_univ,setIntegral_univ] at hh
    exact hh.le
  have h₂ := (pair_expected hm (by linarith [hγ.2] : 0 < -(γ+1))
    (by linarith) (by positivity : 0 < 2*R) x R).scale (by positivity : 0 ≤ G/q)
  have h₃ := (far_expected hm.density hk hR x).scale (by positivity : 0 ≤ G*q^(-ν₀)*2^κ)
  rw [show κ- -(γ+1) = 1-ν₀ by linarith] at h₂
  have hh := (h₁.add h₂).add h₃
  refine ⟨hh.integrable,hh.le.trans_eq ?_⟩
  unfold rate
  ring

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
