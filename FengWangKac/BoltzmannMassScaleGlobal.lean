import FengWangKac.BoltzmannMassScaleCriterion
import FengWangKac.BoltzmannLeftPeakGlobal

/-! # High density truncations and uniform entropic chaos -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace MorreyTest
open LogPeak
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hp : 3/(3+γ) < P) :
    (∀ T > (0:ℝ), Check u T (-γ-2) P) ↔
    ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C A L g (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] g t := by
  obtain ⟨δ,hδ,h⟩ := WindowMass.criterion hl hb hc one_pos
  rw [← h.global_iff hl hf hb hg hd hc]
  exact ⟨fun hw t ht => (h t ht).mpr ((at_time hl hb hc ht hp).mp (hw t ht)),
    fun hw t ht => (at_time hl hb hc ht hp).mpr ((h t ht).mp (hw t ht))⟩

/-- It suffices to test the logarithmic truncation bound only at the end of intervals
    on which pointwise entropic chaos has already been established. -/
theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hp : 3/(3+γ) < P)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      Check u T (-γ-2) P) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨δ,hδ,hh⟩ := WindowMass.criterion hl hb hc one_pos
  exact hh.uniform_chaos hl hf hb hg hd hc fun T ht he =>
    (hh T ht).mpr ((at_time hl hb hc ht hp).mp (h T ht he))

theorem chaos_obstruction (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ t > (0:ℝ), (∀ y ∈ Icc 0 t, CompactChaos.Point (particles hf.slice hb.folded S.soft) u y) ∧
      ∀ P > 3/(3+γ), ∀ s > (0:ℝ), ∀ T > s, t ∈ Icc s T →
        ∀ Z : ℝ → ℝ, Measurable Z → (∀ y, 0 < Z y) →
        (∀ᵐ y ∂volume.restrict (Ioc s T), High (u y) P (Z y)) →
        Tendsto (fun n : ℕ => (∫ y in Ioc s T, trunc (-γ-2) Z n y)/(n:ℝ)) atTop atTop := by
  obtain ⟨t,ht,ht',_,hw,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  refine ⟨t,ht,hw,?_⟩
  intro P hp s hs T hT h₀ Z hm hz hu
  apply MorreyTest.divergence
  exact fun h => (LeftPeak.type_iff hl hb hc ht).mp ht'
    ((at_time hl hb hc ht hp).mp ⟨s,hs,T,hT,h₀,Z,hm,hz,hu,h⟩)

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
