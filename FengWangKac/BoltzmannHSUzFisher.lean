import FengWangKac.BoltzmannHSUzLocal
import FengWangKac.BoltzmannHSLzAngular
import FengWangKac.BoltzmannHSEzLocal

/-! # Local Fisher control for the critical continuation argument -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}

theorem local_fisher (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) :
    Continuation.Critical.LocalFisher b γ ν₀ := by
  obtain ⟨M,hM,h⟩ := angular hb
  have hc : CapBound b ν₀ M := h
  exact hc.local_fisher hM hγ hb.folded

end Fisher.LocalCap
end FengWangKac.Boltzmann
