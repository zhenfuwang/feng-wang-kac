import FengWangKac.BoltzmannThermalCoolingInitial

/-! # A common smoothing bound for the global near-equilibrium theorem -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

/-- The common time-dependent bound on the peak becomes constant at large times. -/
theorem _root_.FengWangKac.Boltzmann.ISV.near_smoothing
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3)
    (hα : 1-P*(1+γ/3) < α) (hu : 3*α < ν₀*P) (hT : 0 < τ) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X > (0:ℝ), ∃ M > (0:ℝ), ∃ η > (0:ℝ),
      ∀ ⦃Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃w : Velocity⦄
        (hf : Datum f C a L), ISV.Criterion (unfolded b) γ ν₀ Λ →
        (∀ M ≥ (1:ℝ), M^P*volume.real {v | M < f v} ≤ W₀) →
        moment (2*(n+6)) f ≤ N₀ →
        velocityEntropy f (thermal τ w) ≤ η →
        let Z := particles hf.slice hb.folded hγ
        ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
          UniformFloor q ∧ UniformChaos Z q ∧
          (∀ t ≥ (0:ℝ), ∀ R > (0:ℝ), R^P*volume.real {v | R < q t v} ≤ X) ∧
          ∀ t > (0:ℝ), ∀ v, q t v ≤ max M ((α/2*t)^(-α⁻¹)) := by
  obtain ⟨n,hn⟩ := ISV.near_weak hγ hb hc hp hq hT
  obtain ⟨i,hi⟩ := bound hγ hb hc hp hq hα hu
  obtain ⟨_,h⟩ := ThermalTail.range hγ hb hc hp hq
  refine ⟨max n i,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,η,hη,hh⟩ := hn W₀ N₀
  have h₀ := le_max_left (1:ℝ) X
  have hy : 1 ≤ 2*max 1 X := by linarith only [h₀]
  obtain ⟨M,hM,hb'⟩ := hi _ hy N₀
  refine ⟨X,hX,M,hM,η,hη,?_⟩
  intro Λ C a L f w hf hg hw hm he Z
  obtain ⟨q,hs,hr,hl,hz,hD⟩ := hh hf hg hw (moment_below hf.slice hm (le_max_left _ _)) he
  refine ⟨q,hs,hr,hl,hz,hD,fun t ht => ?_⟩
  obtain ⟨c,K,s,L',hsol⟩ := hs.classical.estimates
    (show Datum (q 0) C a L by rwa [hs.initial]) hb hγ ht.le
  refine hb' hsol (by rw [hs.initial]; exact moment_below hf.slice hm (le_max_right _ _))
    ?_ _ ⟨ht,le_rfl⟩
  intro r hr'
  have hf' := density (hsol.slice _ hr')
  refine of_weak hf' (by linarith only [h.high]) h₀ ?_
  intro V hV
  rw [HighTail.size_volume hf']
  exact (hD r hr'.1 V (one_pos.trans_le hV)).trans (le_max_right _ _)

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
