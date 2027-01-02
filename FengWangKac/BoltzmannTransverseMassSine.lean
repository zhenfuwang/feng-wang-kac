import FengWangKac.BoltzmannTransverseMassAngle

/-! # Intersections of strips in terms of the sine of the angle -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def sine (e u : Direction) : ℝ := ‖side e (u:Velocity)‖

theorem as_incoming (u : Direction) : incoming ((u:Velocity),0) = u := by
  have hs : speed ((u:Velocity),0) = 1 := by simp [speed,relative]
  apply Subtype.ext
  rw [incoming_eq (by rw [hs]; norm_num),hs]
  simp [relative]

theorem angle_bound (e u : Direction) (ha : 0 < a) (hR : 0 < R) :
    volume.real (strip (e:Velocity) R a ∩ strip (u:Velocity) R a) ≤
      16*stripCost * R * a^2 * (max (a/R) (sine e u))⁻¹ := by
  have h := crossing (x := (u:Velocity)) (w := 0) (le_refl 1) (by simp) ha hR e
  rwa [as_incoming,sub_zero,mul_one] at h

theorem sine_scale (e : Direction) (x w : Velocity) :
    ‖side e (x-w)‖ = ‖x-w‖ * sine e (incoming (x,w)) := by
  let p := (x,w)
  have h : side e (relative p) = speed p • side e (incoming p : Velocity) := by
    conv_lhs => rw [← FengWangKac.Boltzmann.relative_eq p]
    rw [side,side,real_inner_smul_right,smul_sub,smul_smul]
  change ‖side e (relative p)‖ = speed p * _
  rw [h,norm_smul,Real.norm_of_nonneg (speed_nonneg _)]
  rfl

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
