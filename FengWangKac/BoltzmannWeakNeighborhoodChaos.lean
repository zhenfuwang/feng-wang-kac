import FengWangKac.BoltzmannWeakNeighborhoodOpen
import FengWangKac.BoltzmannThermalCoolingMass
import FengWangKac.BoltzmannThermalTailChaos

/-! # Time-uniform stability and entropic chaos around any classical reference -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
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
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem _root_.FengWangKac.Boltzmann.ISV.weak_neighborhood
    (hf : Datum (q₀ 0) C a L) (hq : GlobalClassical b γ₁ q₀)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₁ : VerySoft γ₁)
    (hg : Fisher.SphereGap (unfolded b) Λ₀) (hd : γ₁^2 ≤ 4*Λ₀)
    (hc : γ₁+ν₀ ≤ -2)
    (hp : 3 < P*(3+γ₁+ν₀)) (hq' : P*(3+γ₁) < 3) :
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ d > (0:ℝ),
      ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), |γ-γ₁| < d → γ+ν₀ < -2 →
        ISV.Criterion (unfolded b) γ ν₀ Λ →
        (∀ M ≥ (1:ℝ), M^P*volume.real {v | M < f v} ≤ W₀) →
        moment (2*(n+6)) f ≤ N₀ → velocityL1 f (q₀ 0) ≤ δ →
        let Z := particles hf.slice hb.folded hγ
        ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
          UniformFloor q ∧ UniformChaos Z q ∧
          ∀ t ≥ (0:ℝ), velocityL1 (q t) (q₀ t) ≤ ε ∧
            ∀ M > (0:ℝ), M^P*volume.real {v | M < q t v} ≤ X := by
  obtain ⟨n,hn⟩ := perturb hf hq hb h₁ hg hd hc hp hq'
  refine ⟨n,fun W₀ N₀ => ?_⟩
  obtain ⟨X,hX,h⟩ := hn W₀ N₀
  have hX' := zero_lt_one.trans_le hX
  refine ⟨2^P*X,by positivity,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,he⟩ := h ε hε
  obtain ⟨d,hd',hr⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ,hδ,d,hd',?_⟩
  intro γ Λ C a L f hf hγ hclose hcrit hg hw hm hi Z
  have hfr := hr (a := γ) ⟨by rwa [mem_ball,Real.dist_eq],hγ⟩
  have hw' : HighTail.Weak f P 1 W₀ := by
    intro M hM
    rw [HighTail.size_volume (Cooling.density hf.slice)]
    exact hw _ hM
  obtain ⟨q,hs,hu,hz⟩ := hfr hf hγ hcrit hg.gap hg.square hw' hm hi
  refine ⟨q,⟨hu.initial,hs,hu.unique,hu.estimates,hu.fisher,hu.short⟩,
    hu.entropy,hu.lower,hu.chaos,fun t ht => ⟨(hz t ht).2,fun M hM => ?_⟩⟩
  obtain ⟨c,C',a',B',hr⟩ := hu.solution t ht
  exact distribution (hz t ht).1 (Cooling.density (hr.slice _ (right_mem_Icc.mpr ht))) hM

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
