import FengWangKac.BoltzmannFisherRateRegular

/-! # Arbitrary finite weak time bounds for every fixed exponent above one -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

/-- Each fixed ball radius has its own weak time norm. The constants are
uniform over radii, and the norm need not be small near the right endpoint. -/
def FiniteRate (u : ℝ → Velocity → ℝ) (T q a : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ X > (0:ℝ), Fisher u s T q a X

theorem FiniteRate.regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hq : 1 < q)
    (h : FiniteRate u T q (-γ-ν₀-2+ν₀/q)) : Partial.LocallyBounded u T := by
  obtain ⟨s,hs,X,_,h⟩ := h
  have hp := one_pos.trans hq
  have h₀ := h.control hl hs.1 hp
  have he : -γ-ν₀-2 < 1 := by linarith [S.soft.1,hb.exponent.1]
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  exact h₀.regular hl hb hc hs.1 hs.2 hq (by nlinarith)

theorem finite_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hq : 1 < q) :
    FiniteRate u T q (-γ-ν₀-2+ν₀/q) ↔ Partial.LocallyBounded u T := by
  refine ⟨FiniteRate.regular hl hb hc hq,fun h => ?_⟩
  obtain ⟨s,hs,hh⟩ := (LocalFisher.mixed_iff hl hb hc ht hq.le).mpr h 1 one_pos
  exact ⟨s,hs,1,one_pos,hh⟩

theorem control_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hq : 1 < q)
    (hα : (-γ-ν₀-α)*q+ν₀ < 2*q) (hα' : α ≤ 2) :
    (∃ s ∈ Ico (0:ℝ) T, ∃ X > (0:ℝ), Control u s T (-γ-ν₀) ν₀ q α X) ↔
      Partial.LocallyBounded u T := by
  constructor
  · rintro ⟨s,hs,X,_,h⟩
    exact h.regular hl hb hc hs.1 hs.2 hq hα
  intro h
  obtain ⟨s,hs,X,hX,hf⟩ := (finite_iff hl hb hc ht hq).mpr h
  have hp := one_pos.trans hq
  refine ⟨s,hs,X,hX,fun r hr H hH A hA => (hf.control hl hs.1 hp r hr H hH A hA).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hH (by nlinarith)) hX.le) (by positivity)

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
