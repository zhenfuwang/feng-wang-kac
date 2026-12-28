import FengWangKac.BoltzmannCurvatureUniversal
import FengWangKac.BoltzmannContinuationRates
import FengWangKac.BoltzmannExamplesRates

/-! # Global existence and entropic chaos at gamma equal to negative two -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Curvature
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Appendix.Regularized Appendix.Regularized.Transport Higher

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
variable {U₀ V₀ : Frame} {F₀ : Velocity → Velocity → ℝ} {d₁ d₂ : Direction} {i : Fin 3}

theorem endpoint (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ u, Continuation.Conclusions b (-2) f C a L u
      (LongTime.particles hf.slice hb.folded (show VerySoft (-2) by norm_num [VerySoft])) :=
  Continuation.subcritical hf hb (by norm_num [VerySoft]) (sphere_gap (unfolded b))
    (by norm_num) (by linarith [hb.exponent.1])

theorem admissible (hf : Examples.Admissible f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ C a L u Z, Continuation.Conclusions b (-2) f C a L u Z := by
  obtain ⟨C,a,L,h⟩ := hf
  obtain ⟨u,hu⟩ := endpoint h hb
  exact ⟨C,a,L,u,_,hu⟩

end Curvature

end FengWangKac.Boltzmann
