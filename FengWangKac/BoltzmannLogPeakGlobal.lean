import FengWangKac.BoltzmannLogPeakCondition

/-! # A logarithmic endpoint test for regularity and uniform entropic chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LogPeak
open RightPeak MassTime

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

theorem obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (ht : FiniteLife b γ f T) : ¬ LogBound u (-γ-2) T := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  exact fun h => MassTime.obstruction hl hf hb hg hd hc ht
    (to_test hl ht.1.le ⟨P₂.pos,P₂.sub⟩ h)

theorem log_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ s > 0, LogBound u (-γ-2) s) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  exact ⟨fun h => (test_iff hl hf hb hg hd hc).mp fun s hs =>
    to_test hl hs.le ⟨P₂.pos,P₂.sub⟩ (h s hs),fun h s hs =>
      from_finite P₂.pos ((RadialTrace.finite_iff hl hf hb hg hd hc).mpr h s hs)⟩

theorem log_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ s > 0, LogBound u (-γ-2) s) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  RightPeak.chaos hl hf hb hg hd hc ((weak_iff hl hf hb hg hd hc).mpr
    ((log_iff hl hf hb hg hd hc).mp h))

theorem log_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T) :
    LogBound u (-γ-2) T ↔ T ∈ smoothTimes u := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  exact ⟨fun h => (test_at hl hb hc he ht).mp
    (to_test hl ht.le ⟨P₂.pos,P₂.sub⟩ h),fun h =>
      from_finite P₂.pos ((RadialTrace.finite_at hl hb hc he ht).mpr h)⟩

end LogPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
