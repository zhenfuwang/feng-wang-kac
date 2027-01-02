import FengWangKac.BoltzmannTransversePeakGrid

/-! # Invariance of the weighted partner return under changes of tangent -/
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
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

def value (γ : ℝ) (f g : Velocity → ℝ) (x : Velocity) (Z : Spin → Velocity) (ξ : Spin) :=
  Spread.weight γ ξ * g (partner x ξ) * (f (x+Z ξ)-f x/8)

theorem value_int (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f x)
    (hg : Partners f g x X M B j ρ) (γ : ℝ) {Z : Spin → Velocity} (hZ : Continuous Z) :
    Integrable (value γ f g x Z) (spinLaw γ) := by
  have hi := (partner_volume γ x hg.measurable hg.mass.integrable).1
  have hp := hf.pos x
  refine (hi.mul_const (f x)).mono' (hi.aestronglyMeasurable.mul
    (((hc.comp (continuous_const.add hZ)).sub continuous_const).aestronglyMeasurable)) ?_
  filter_upwards with ξ
  have h₀ := mul_nonneg (Spread.weight_nonneg γ ξ) (hg.nonneg (partner x ξ))
  rw [value,Real.norm_eq_abs,abs_mul,abs_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hf.pos (x+Z ξ)],
    by linarith [hm (x+Z ξ)]⟩) h₀

theorem value_eq (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f x)
    (hg : Partners f g x X M B j ρ) (γ s : ℝ) (i : Fin n) :
    (∫ ξ, value γ f g x (center s i) ξ ∂spinLaw γ) =
      ∫ ξ, value γ f g x (recoil s) ξ ∂spinLaw γ := by
  have h₁ : Continuous (recoil s) :=
    continuous_const.smul (spoke_continuous.comp (continuous_id.prodMk continuous_const))
  unfold spinLaw
  rw [integral_prod _ (value_int hf hc hm hg γ (center_continuous _ _)),
    integral_prod _ (value_int hf hc hm hg γ h₁)]
  apply integral_congr_ae
  filter_upwards with d
  exact frame_integral (x := circle 0) (y := tangent i) (u := circle 0) (v := circle (π/2))
    rfl (by rw [tangent_norm,circle_norm]) (by
      rw [perpendicular,circle_inner,zero_sub,cos_neg,cos_pi_div_two])
    (fun e a => |d|^(-γ) * g (x-d • e) * (f (x+tan (s/2) • (d • a))-f x/8))

theorem distance (x : Velocity) (ξ : Spin) : ‖x-partner x ξ‖ = |ξ.1| := by
  rw [partner,sub_sub_cancel,spoke_norm]

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
