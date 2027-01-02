import FengWangKac.BoltzmannLandingSum
import FengWangKac.BoltzmannLandingNarrow

/-! # Critical ball growth implies angular dispersion after any positive delay -/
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

theorem cones (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (hu : κ < 3) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hs : 0 ≤ s) (hs' : s < s₀) (hK : 1 ≤ K) :
    AngularPressure.Cones u s₀ T κ := by
  have hk' : 0 < κ := by linarith
  let α := (3-κ)/4
  have ha : 0 < α := by unfold α;linarith
  have ha' : α ≤ 1/2 := by unfold α;linarith
  have h₁ : 0 < 3-κ-2*α := by unfold α;linarith
  obtain ⟨C,hC,h⟩ := profiles hl hb hk hu.le he hν hm hs hs' hK ha ha'
  intro δ hδ
  obtain ⟨a,ha₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℝ)).and (h.and (narrow h₁ hδ C)))
  have hap := zero_lt_one.trans_le (ha₀ a le_rfl).1
  refine ⟨1/(16*a),by positivity,?_⟩
  intro θ hθ
  obtain ⟨hz,hθ'⟩ := reciprocal hap hθ
  obtain ⟨hz',⟨H,hH,hp⟩,hc⟩ := ha₀ _ hz
  have hθ₀ := hθ.1
  rw [← hθ'] at hc
  let d := δ*θ^(κ-2)
  have hd : 0 ≤ d := by unfold d;positivity
  refine ⟨d*K+(3^κ*H+2^κ),by positivity,fun r hr => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro x e
  have ht' := Ioc_subset_Icc_self ht
  have hmt := hm t ⟨hs'.le.trans ht'.1,ht'.2⟩
  have hh := hp.sum ht' hmt.density hk hu.le hz' (by positivity) hθ' hH hd hc x e r hr
  have h₃ := (reserve_le hmt.density hr hk' x).trans
    (mul_le_mul_of_nonneg_left (hmt.truncate hk' hr x) (by norm_num : (0:ℝ) ≤ 2))
  change RadialPressure.part (u t) x e κ θ r ≤ d*_ + _
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ hd]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
