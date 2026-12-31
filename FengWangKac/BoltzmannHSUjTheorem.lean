import FengWangKac.BoltzmannHSUjCrossing
import FengWangKac.BoltzmannHSEmModerate

/-! # An all-time interval of global existence and chaos beyond the critical line -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Stability
open Late
variable {γ₁ : ℝ}

/-- At criticality the global regular solution is bounded by one constant
on the full time axis. It remains stable in the uniform time norm among
kinetic exponents obeying the spherical Fisher condition. -/
theorem critical_bounded (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₁ : VerySoft γ₁) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ₁^2 ≤ 4*Λ) (he : γ₁ + ν₀ = -2) :
    ∃ q, Conclusions b γ₁ f C a L q (particles hf.slice hb.folded h₁) ∧
      Bounded q ∧ Robust b γ₁ f C a L q hf hb.folded :=
  Late.crossing hf hb h₁ hg hd he (Critical.moderate_peak hb h₁ he)

/-- For a strict spherical margin there is a nonempty interval of
supercritical exponents, for this datum, where the full classical
conclusions hold. The interval width is independent of time. -/
theorem global_crossing (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₁ : VerySoft γ₁) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ₁^2 < 4*Λ) (he : γ₁ + ν₀ = -2) :
    ∃ q, Conclusions b γ₁ f C a L q (particles hf.slice hb.folded h₁) ∧
    ∃ M > (0:ℝ), ∀ ε > (0:ℝ), ∃ d > (0:ℝ), -3 < γ₁-d ∧
      ∀ γ ∈ Icc (γ₁-d) γ₁, ∃ hγ : VerySoft γ, ∃ u,
        GlobalClassical b γ u ∧ Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) ∧
        ∀ t ≥ 0, velocityL1 (u t) (q t) ≤ ε ∧ ∀ v, u t v ≤ M := by
  obtain ⟨q,hq,_,hh⟩ := critical_bounded hf hb h₁ hg hd.le he
  exact ⟨q,hq,hh.interval h₁ hg hd⟩

end Stability
end Continuation
end FengWangKac.Boltzmann
