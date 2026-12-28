import FengWangKac.BoltzmannAppendixReflectedBudget

/-! # One grazing budget for both orders of velocity differentiation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def grazingPrice (b : Angular) (γ ν l D : ℝ) :=
  absorptionCost b ν (π/2) l D * convolutionCost γ

theorem grazingPrice_nonneg (hb : PowerAngles b β ν₀ (π/2) l D') (γ : ℝ) :
    0 ≤ grazingPrice b γ ν₀ l D' :=
  mul_nonneg (absorptionCost_nonneg hb) (convolutionCost_nonneg γ)

theorem grazing_restriction (hb : b.Folded) (hν : 0 < ν₀) (he : 0 < ε) (r : ℝ) :
    (angleMeasure (tilted b (π/2) hν he)).restrict (Iic r) =
      (regularAngles b ν₀ (π/2) ε).restrict (Ioc 0 r) := by
  rw [tilted_angles]
  apply Measure.restrict_congr_set
  filter_upwards [angular_range hb (regularAngles_le hν he b (π/2))] with s hs
  exact propext ⟨fun hr => ⟨hs.1,hr⟩,fun hr => hr.2⟩

variable {σ' : Spin → Spin} {P' : ℝ → Spin → ℝ}

theorem small_angles (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (he : 0 < ε) (hr : r ≤ 1) (h : Reflection γ σ') (hB : 0 ≤ B) (v : Velocity)
    (hi : Integrable (Function.uncurry P')
      ((angleMeasure (tilted b (π/2) hb.exponent.1 he)).prod (spinLaw γ)))
    (hp : ∀ x : Spin, 0 < x.1 →
      Absorption r (multiplierPrice ν₀ l D' * r) (B * envelope v x)
        (fun θ => P' θ x + P' θ (σ' x))) :
    (∫ θ in Iic r, ∫ x, P' θ x ∂spinLaw γ ∂angleMeasure (tilted b (π/2) hb.exponent.1 he)) ≤
      B * grazingPrice b γ ν₀ l D' * bracket v^2 := by
  letI := hb.finite he
  rw [grazing_restriction hb.folded hb.exponent.1 he]
  rw [tilted_angles] at hi
  have hj : Integrable (Function.uncurry P')
      (((regularAngles b ν₀ (π/2) ε).restrict (Ioc 0 r)).prod (spinLaw γ)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.integrableOn
  have hc := mul_nonneg hB (absorptionCost_nonneg hb)
  have ht : r ≤ π/2 := hr.trans (by simpa using Real.sin_le (half_pos Real.pi_pos).le)
  refine (reflected_budget hγ h hc v hj ?_).trans_eq (by unfold grazingPrice; ring)
  intro x hx hq
  refine (absorb hb he ht hr (mul_nonneg hB (envelope_pos v x).le) hq (hp x hx)).trans_eq ?_
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
