import FengWangKac.BoltzmannHSLlNear

/-! # The initial trace, quantitative rates and long-time chaos for near-thermal data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


/-- The small entropy threshold and the ceiling may be chosen before
the datum and the kinetic exponent in this compact interval. -/
theorem _root_.FengWangKac.Boltzmann.ISV.near_equilibrium
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (C a L : ℝ) :
    ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃w : Velocity⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), γ₀ ≤ γ →
      ISV.Criterion (unfolded b) γ ν₀ Λ →
      velocityEntropy f (thermal T w) ≤ η →
      let Z := particles hf.slice hb.folded hγ
      ∃ u, ISV.Conclusions b γ f C a u Z ∧ Relaxes u (equilibriumDensity f) ∧
        UniformFloor u ∧ UniformChaos Z u ∧ ∀ t ≥ 0, ∀ y, u t y ≤ M := by
  obtain ⟨M,hM,η,hη,h⟩ := gaussian_neighbourhood hb h₀ hT C a L
  refine ⟨M,hM,η,hη,?_⟩
  intro γ Λ f w hf hγ hge hg he
  obtain ⟨u,hs,hu,hm⟩ := h hf hγ hge hg.gap hg.square he
  exact ⟨u,⟨hu.initial,hs,hu.unique,hu.estimates,hu.fisher,hu.short⟩,
    hu.entropy,hu.lower,hu.chaos,hm⟩

end Continuation.Damping
end FengWangKac.Boltzmann
