import FengWangKac.BoltzmannSeedFloorChoice
import FengWangKac.BoltzmannCompactChaosZone

/-! # Common angular bounds under vanishing viscosity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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
namespace Seed
open Relaxation

/-- The constants in the spreading estimate only use upper angular moments
and a lower bound near right angles. The power of the singularity at zero
is allowed to vary from one approximating law to another. -/
structure Bounds (b : Angular) (B l ν : ℝ) : Prop where
  power : ∃ β' ν' l' D', PowerAngles b β' ν' (π/2) l' D' ∧ ν' < 1
  first : ClassicalUpgrade.moment b ≤ B
  second : b.betaTwo ≤ B
  lower : ∀ ⦃η : ℝ⦄, 0 < η → η ≤ 1/4 → angleMeasure b (zone η) ≠ ⊤ ∧
    angularDensity l ν * η ≤ (angleMeasure b).real (zone η)

def budget (b : Angular) := max (ClassicalUpgrade.moment b) b.betaTwo + 1

theorem budget_pos (b : Angular) : 0 < budget b :=
  by unfold budget; linarith only [b.second_pos,le_max_right (ClassicalUpgrade.moment b) b.betaTwo]

theorem bounds (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    Bounds b (budget b) l ν₀ := by
  refine ⟨⟨_,_,_,_,hb,hν⟩,?_,?_,fun _ h he => zone_measure hb h he⟩
  · unfold budget
    linarith only [le_max_left (ClassicalUpgrade.moment b) b.betaTwo]
  · unfold budget
    linarith only [le_max_right (ClassicalUpgrade.moment b) b.betaTwo]

theorem eventual (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∀ᶠ n in atTop, Bounds (S.law n) (budget b) l ν₀ := by
  have h (P : ℝ) : ∀ᶠ n in atTop, S.coefficient n * P < 1 :=
    (show Tendsto (fun n => S.coefficient n * P) atTop (𝓝 0) by
      simpa using S.small.mul_const P).eventually (gt_mem_nhds one_pos)
  filter_upwards [h (ClassicalUpgrade.moment S.extra),h S.extra.betaTwo] with n h₁ h₂
  refine ⟨S.angular n,?_,?_,fun _ h he => CompactChaos.zone_lower S hb n h he⟩
  · rw [(S.adds n).first (S.range n).1.le S.base S.first]
    exact add_le_add (le_max_left _ _) h₁.le
  · rw [(S.adds n).second]
    exact add_le_add (le_max_right _ _) h₂.le

def charge (B K : ℝ) := 4*radial K*B

theorem charge_pos (hB : 0 < B) (hK : 1 ≤ K) : 0 < charge B K := by
  have := radial_pos hK
  unfold charge
  positivity

theorem Bounds.fee_le (hb : Bounds b B l ν₀) (hK : 1 ≤ K) :
    fee b K ≤ charge B K :=
  mul_le_mul_of_nonneg_left hb.second (mul_nonneg (by norm_num) (radial_pos hK).le)

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
