import FengWangKac.BoltzmannLandingUpper

/-! # Lower price of landing in the enlarged target at a comparable deflection -/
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

theorem large (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hd : 0 < spd p) (hr : 0 < r) (ha : 128*r ≤ a) (hu : 4*a ≤ R)
    (hx : ‖x-y‖ ≤ R/4) (h₀ : entry b x r (a/spd p) p σ₀ ≠ 0) :
    π/64*((a/spd p)/128)^2 ≤
      (2*(polarConstant l ν₀ * (2*bend (incoming p) σ₀)^2 * (2*bend (incoming p) σ₀)^ν₀)) *
      (∫ σ, entry b y R ((a/spd p)/4) p σ ∂surface) := by
  have ha₀ : 0 < a := by linarith
  have hR : 0 < R := by linarith
  let s := a/spd p
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨h₁,h₂,h₃⟩ := impact h₀ hr
  have h₄ := (bend_mem hb.folded h₂).2
  have hs' : s ≤ 2 := by unfold s; linarith [Real.pi_le_four]
  obtain ⟨ζ,hζ⟩ := inside (hb.folded _ h₂).1 (by positivity : 0 < s/32) (by linarith)
  let Ω := HSL.cap (ζ:Velocity) (s/128)
  have hΩ := HSL.cap_meas (ζ:Velocity) (s/128)
  let δ := 2*bend (incoming p) σ₀
  have hδ : 0 < δ := by unfold δ; change s < _ at h₁; linarith
  let P := polarConstant l ν₀ * δ^2 * δ^ν₀
  have hP : 0 < P := mul_pos (mul_pos (polarConstant_pos hb.lower_pos _) (by positivity))
    (by positivity)
  have hi := entry_int hg hR (by positivity : 0 < s/4) y p
  refine (HSL.cap_area (unit_norm ζ) (by positivity : 0 < s/128) (by linarith)).1.trans ?_
  change surface.real Ω ≤ 2*P * ∫ σ, entry b y R (s/4) p σ ∂surface
  have he : surface.real Ω = ∫ σ, Ω.indicator (fun _ => (1:ℝ)) σ ∂surface := by
    rw [integral_indicator hΩ,setIntegral_const,smul_eq_mul,mul_one]
  rw [he,← integral_const_mul]
  refine integral_mono_ae ((integrable_const _).indicator hΩ) (hi.const_mul _) ?_
  filter_upwards [lower hb (incoming p)] with σ hl
  by_cases hw : σ ∈ Ω
  · obtain ⟨hz,hz'⟩ := hζ σ (by rwa [show s/32/4 = s/128 by ring])
    have hh : ‖(σ:Velocity)-σ₀‖ ≤ s/8 := by linarith
    obtain ⟨h₅,_,h₆⟩ := nearby h₁ hh
    have h₇ := hl δ hδ hz h₆
    have hv := larger hr ha hu hx hd h₃ hh
    rw [indicator_of_mem hw,entry,wide,if_pos h₅]
    have hj := mul_le_mul h₇ hv (by norm_num : (0:ℝ) ≤ 1/2) (mul_nonneg hP.le (b.nonneg _))
    change (1:ℝ) * _ ≤ P * _ * _ at hj
    linarith only [hj]
  rw [indicator_of_notMem hw]
  exact mul_nonneg (by positivity) (entry_nonneg _ _ _ _ _ _)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
