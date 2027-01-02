import FengWangKac.BoltzmannMassCrossingPlan

/-! # Common scales for a family of collision partner conditions -/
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
namespace MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized
variable {Admissible : (Velocity → ℝ) → Prop}

theorem tune (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hκ₀ : 2 ≤ -(γ₀+ν₀)) (hU : 2 ≤ U) (hm : 0 < m) (hR : 0 < R)
    (hs : Supplies Admissible m R)
    (hprop : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ n : ℕ,
      ∃ n₁ : ℕ, ∃ ε₀ > (0:ℝ), ∃ ε₁ > (0:ℝ),
        ∀ ⦃γ κ : ℝ⦄, VerySoft γ → γ₀ ≤ γ → κ = -(γ+ν₀) → 2 ≤ κ →
          Propagates Admissible b γ κ U ε ε₀ ε₁ n n₁) :
    ∃ n₁ : ℕ, ∃ ε₀ > (0:ℝ), ∀ ⦃a : ℝ⦄, a ∈ Ioc (0:ℝ) (1/5) →
      ∃ V ≥ (1:ℝ), ∀ M : ℝ, ∃ T₀ ∈ Ioc (0:ℝ) 1, ∀ ⦃γ κ : ℝ⦄,
        VerySoft γ → γ₀ ≤ γ → κ = -(γ+ν₀) → 2 ≤ κ →
        Plan Admissible b γ₀ γ ν₀ κ U m R M a ε₀ V T₀ n₁ := by
  have hν := hb.exponent.1
  have hu : ν₀ < 1 := by linarith only [h₀.1,hκ₀]
  have hκ : -(γ₀+ν₀) < 3 := by linarith only [h₀.1,hν]
  obtain ⟨n,ε,hε,hcool⟩ := uniform_cooling h₀ hb hκ hm hR (by linarith : 1 ≤ 128*U)
  obtain ⟨n₁,ε₂,hε₂,ε₁,hε₁,hcarry⟩ :=
    hprop (lt_min hε zero_lt_one) n
  refine ⟨n₁,min ε₂ (ε₁/2),lt_min hε₂ (half_pos hε₁),?_⟩
  intro a ha
  have ha' := ha.1
  obtain ⟨V,hV,hv⟩ := hcool ha'
  refine ⟨V,hV,?_⟩
  intro M
  let X := 2^(n₁+1)*(2^(n₁+1)*M)
  let Y := max 1 (X/(ε₁*a^3))
  have hY : 1 ≤ Y := le_max_left _ _
  have hY' : X ≤ Y*(ε₁*a^3) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  let Z := min (a^3) (ε₁/2*a^3/Y^n₁)
  have hZ : 0 < Z := lt_min (by positivity) (by positivity)
  let P := SpatialStart.cost b (2*U) γ₀ a
  have hP : 0 < P := SpatialStart.cost_pos h₀
    (Appendix.ClassicalUpgrade.firstMoment hb hu) (by linarith) ha'
  refine ⟨min 1 (Z/P),⟨lt_min one_pos (by positivity),min_le_left _ _⟩,?_⟩
  intro γ κ hγ hg he hk
  have hkk : κ ≤ -(γ₀+ν₀) := by linarith only [he,hg]
  refine ⟨h₀,hg,hu,⟨hk,hkk.trans_lt hκ⟩,hU,hs,ha,n,min ε 1,ε₁,Y,min_le_right _ _,hε₁,
    min_le_right _ _,hY,hY',(le_div_iff₀' hP).mp (min_le_right _ _),?_,
    hv hγ hg hk hkk (by linarith) le_rfl (min_le_left _ _)⟩
  intro f S φ u T a' hl ha'' hcuts hF hi hh
  have hf : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  exact hcarry hγ hg he hk hl ha'' hcuts hF (fun _ hr =>
    lighter hr.1 hf le_rfl (min_le_left _ _) (hi _ hr)) hh

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
