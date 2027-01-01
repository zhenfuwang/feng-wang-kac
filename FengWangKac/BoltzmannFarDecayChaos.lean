import FengWangKac.BoltzmannFarDecayGlobal
import FengWangKac.BoltzmannCriticalStabilityChaos

/-! # Global critical mass stability and time-uniform entropic chaos without inverse moment control -/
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
namespace FarDecay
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

/-- A common threshold at the exact exponent, independent of the initial
radius, the moment bound, the maximum and any inverse moment of the data.
The time-uniform ball mass bound and positive-time maximum estimate are
common to all perturbations in the stated class. -/
theorem _root_.FengWangKac.Boltzmann.ISV.critical_mass_stability
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hg : ISV.Criterion (unfolded b) γ ν₀ Λ)
    (hf₀ : Datum (q₀ 0) C₁ a₁ L₂) (hq₀ : GlobalClassical b γ q₀) :
    ∃ n k : ℕ, ∃ B ≥ (1:ℝ), ∃ ε₀ > (0:ℝ), ∀ N : ℝ, ∃ M : ℝ,
      ∀ ⦃R : ℝ⦄, 0 < R → ∃ V ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
        ∀ ⦃C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L),
          (∀ r ∈ Ioc (0:ℝ) R, ∀ x, (1+‖x‖)^n*(∫ v in closedBall x r, f v) ≤ ε₀*r^κ) →
          moment (2*(k+6)) f ≤ N → velocityL1 f (q₀ 0) ≤ δ →
          let Z := particles hf.slice hb.folded hγ
          ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
            UniformFloor q ∧ UniformChaos Z q ∧
            (∀ t ≥ 0, velocityL1 (q t) (q₀ t) ≤ ε ∧ moment (2*(k+6)) (q t) ≤ M ∧
              ∀ r > (0:ℝ), ∀ x, (∫ v in closedBall x r, q t v) ≤ B*r^κ) ∧
            ∀ t > 0, ∀ v, q t v ≤ SharpCooling.upper ν₀ κ V t := by
  have hreg : LongTime.Regular b γ q₀ := by
    intro T hT
    obtain ⟨c,K,s,M,hq⟩ := hq₀.estimates hf₀ hb hγ hT
    exact ⟨c,K,s,L₂+1,M,hq⟩
  obtain ⟨_,_,_,_,hF,_⟩ := Fisher.regular_uniform hreg hf₀.slice hb hγ hg.gap hg.square
  obtain ⟨hU,heq⟩ := BalanceTail.Neighborhood.reference hf₀ hq₀ hb hγ hg.gap hg.square
    (by linarith only [he,hk])
  obtain ⟨U,hU',c₀,hc₀,ht⟩ := tracking hreg hF hU
  obtain ⟨n₁,n₂,ε₀,hε₀,h⟩ := parameters hγ hb he hk hU' hc₀
  refine ⟨n₁,n₂,128*U,by linarith only [hU'],ε₀,hε₀,fun N => ?_⟩
  obtain ⟨M,hM⟩ := h N
  refine ⟨M,?_⟩
  intro R hR
  obtain ⟨a',V,hs⟩ := hM hR
  refine ⟨V,hs.high,fun ε hε => ?_⟩
  have hκ : κ ∈ Ico (2:ℝ) 3 := ⟨by linarith,by linarith only [he,hγ.1,hb.exponent.1]⟩
  obtain ⟨δ,hδ,hd'⟩ := hs.stability hγ hb hκ hreg ht heq hε
  refine ⟨δ,hδ,?_⟩
  intro C a L f hf hi hm hv Z
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg.gap hg.square (by linarith only [he,hk])
  obtain ⟨φ,u,hl⟩ := S.limit_exists
  have hd : Density f := by rw [← hl.initial]; exact hl.density _ le_rfl
  have h₁ : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁ := fun r hr x =>
    (mul_le_mul_of_nonneg_left (CapMass.sample_ball hd hr.1 x)
      (by positivity : 0 ≤ (1+‖x‖)^n₁)).trans (hi r hr x)
  obtain ⟨q,hq,hu,_,hz,hcool⟩ := hd'.global hl hb hf hg.gap hg.square he hk
    h₁ hm hv
  exact ⟨q,⟨hu.initial,hq,hu.unique,hu.estimates,hu.fisher,hu.short⟩,hu.entropy,hu.lower,
    hu.chaos,fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.ball⟩,hcool⟩

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
