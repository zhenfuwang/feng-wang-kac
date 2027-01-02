import FengWangKac.BoltzmannDiffuseOccupancy
import FengWangKac.BoltzmannSharpCoolingReserve

/-! # A common supply for the peak and the local mass equations -/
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
namespace Diffuse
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
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}

theorem Patch.transfer (h : Patch f M c₀ δ ρ) (hg : Measurable g)
    (hfg : f =ᵐ[volume] g) : Patch g M c₀ δ ρ := by
  intro x
  obtain ⟨Ω,hm,hδ,ho⟩ := h x
  let Ω' := Ω ∩ {w | c₀*M^3 ≤ g w}
  have he : Ω' =ᵐ[volume] Ω := by
    filter_upwards [hfg] with w hw
    change (w ∈ Ω') = (w ∈ Ω)
    exact propext ⟨fun h => h.1,fun h => ⟨h,(ho w h).2.2.trans_eq hw⟩⟩
  refine ⟨Ω',hm.inter (measurableSet_le measurable_const hg),
    hδ.trans_eq (measureReal_congr he).symm,?_⟩
  exact fun w hw => ⟨(ho w hw.1).1,(ho w hw.1).2.1,hw.2⟩

theorem Patch.reserve (h : Patch f M c₀ δ ρ) (hf : Density f)
    (hM : 1 ≤ M) (hc : 0 < c₀) (hδ : 0 < δ) :
    SharpCooling.Reserve f (δ*min c₀ 1) (M+1) := by
  obtain ⟨Ω,hm,hv,ho⟩ := h 0
  have hp := lt_min hc zero_lt_one
  refine ⟨by positivity,by positivity,Ω.indicator (fun _ => min c₀ 1),
    measurable_const.indicator hm,?_,?_,?_,?_,?_,?_⟩
  · exact (integrableOn_const (finite (fun v hv => (ho v hv).1))).integrable_indicator hm
  · rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hv hp.le
  · exact fun v => indicator_nonneg (fun _ _ => hp.le) _
  · intro v
    by_cases h : v ∈ Ω
    · rw [indicator_of_mem h]
      exact (min_le_left _ _).trans ((le_mul_of_one_le_right hc.le
        (one_le_pow₀ hM)).trans (ho v h).2.2)
    rw [indicator_of_notMem h]
    exact hf.nonneg v
  · intro v
    by_cases h : v ∈ Ω
    · rw [indicator_of_mem h]
      exact min_le_right _ _
    rw [indicator_of_notMem h]
    exact zero_le_one
  intro v hv
  have he : v ∈ Ω := by
    by_contra h
    rwa [indicator_of_notMem h,lt_self_iff_false] at hv
  have h := (ho v he).1
  nlinarith [bracket_sq v,norm_nonneg v]

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
