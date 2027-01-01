import FengWangKac.BoltzmannUniformDataMargins
import FengWangKac.BoltzmannThermalTailChaos

/-! # A common strict strip for weak distribution classes with a Gaussian lower bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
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
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)

/-- The width, weak distribution constant and positive-time height bound work
simultaneously for all admissible data with the indicated initial controls.
Neither the initial Fisher information nor any pointwise derivative bound
enters these constants. -/
theorem _root_.FengWangKac.Boltzmann.ISV.distribution_crossing
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hP : 3 < P) (hq : P*(1-ν₀) < 3)
    (hα : 1-P*(1-ν₀)/3 < α) (hu : 3*α < ν₀*P)
    (hc : 0 < c₀) (ha : 0 < A₀) (hτ : 0 < τ) (w : Velocity) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ m : ℕ, ∀ N₁ : ℝ,
      ∃ d > (0:ℝ), ∃ X > (0:ℝ), ∃ M > (0:ℝ),
      ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L) (hγ : VerySoft γ),
        γ+ν₀ < -2 → -2-d ≤ γ+ν₀ →
        ISV.Criterion (unfolded b) γ ν₀ Λ →
        (∀ v, bell c₀ A₀ v ≤ f v) → SameMoments f (thermal τ w) →
        (∀ V ≥ (1:ℝ), V^P*volume.real {x | V < f x} ≤ W₀) →
        moment (2*(n+6)) f ≤ N₀ → moment (2*(m+6)) f ≤ N₁ →
        let Z := particles hf.slice hb.folded hγ
        ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
          UniformFloor q ∧ UniformChaos Z q ∧
          (∀ t ≥ (0:ℝ), ∀ V > (0:ℝ), V^P*volume.real {x | V < q t x} ≤ X) ∧
          ∀ t > 0, ∀ v, q t v ≤ max M ((α/2*t)^(-α⁻¹)) := by
  obtain ⟨γ₀,γ₂,h₀,h₂,hle,he,hs,hp,hq',hα'⟩ := margins hb hν hP hq hα hu
  obtain ⟨n,hn⟩ := global h₀ h₂ hle.le hb hs hp hq' hα' hu hc ha hτ w
  refine ⟨n,fun W₀ N₀ => ?_⟩
  obtain ⟨m,hm⟩ := hn W₀ N₀
  refine ⟨m,fun N₁ => ?_⟩
  obtain ⟨d,hd,X,hX,M,hM,h⟩ := hm N₁
  have hX' := one_pos.trans_le hX
  refine ⟨min d (γ₂-γ₀),lt_min hd (sub_pos.mpr hle),2^P*X,by positivity,M,hM,?_⟩
  intro γ Λ C a L f hf hγ hcrit hδ hg hl heq hw hm hm' Z
  have hγ' : γ ∈ Icc γ₀ γ₂ :=
    ⟨by linarith only [hδ,he,min_le_right d (γ₂-γ₀)],by linarith only [he,hcrit]⟩
  have hw' : HighTail.Weak f P 1 W₀ := by
    intro V hV
    rw [HighTail.size_volume (density hf.slice)]
    exact hw _ hV
  obtain ⟨q,hq,hr,hy,hz⟩ := h hf hγ hγ' hcrit (by linarith only [hδ,min_le_left d (γ₂-γ₀)])
    hg.gap hg.square hl heq hw' hm hm'
  refine ⟨q,⟨hr.initial,hq,hr.unique,hr.estimates,hr.fisher,hr.short⟩,
    hr.entropy,hr.lower,hr.chaos,?_,hz⟩
  intro t ht V hV
  obtain ⟨_,_,_,_,hu⟩ := hr.solution t ht
  exact distribution (hy _ ht) (density (hu.slice _ (right_mem_Icc.mpr ht))) hV

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
