import FengWangKac.BoltzmannSuperlevelTrace

/-! # Exact singular set criteria without restrictions on the supercritical deficit -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

open Partial Partial.Smoothing LocalMass LocalMass.Interior LocalMass.Kato LocalMass.Kato.InteriorTrace
variable {κ : ℝ}
open SliceBound

theorem regular_def (ht : 0 < T) : T ∈ smoothTimes u ↔ LocallyBounded u T := by
  simp [smoothTimes,singular,ht]

theorem smooth_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (ht : 0 < T) :
    T ∈ smoothTimes u ↔ FiniteHeight (u T) :=
  (regular_def ht).trans (regular_height_iff hl hb hc ht)

theorem singular_eq_height (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    singular u = {t | 0 < t ∧ ¬ FiniteHeight (u t)} := by
  ext t
  simp only [singular,mem_setOf_eq]
  exact and_congr_right fun ht => not_congr (regular_height_iff hl hb hc ht)

theorem singular_eq_power (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    singular u = {t | 0 < t ∧ ∀ m > -(γ+ν₀), ∀ K, ¬ CapMass.Growth (u t) 0 K m} := by
  ext t
  simp only [singular,mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  rw [regular_power_iff hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) ht]
  simp

theorem singular_eq_trace (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hn : Admissible (-(γ+ν₀)) ν₀ n) :
    singular u = {t | 0 < t ∧ ¬ Trace (u t) (-(γ+ν₀)) n} := by
  ext t
  simp only [singular,mem_setOf_eq]
  exact and_congr_right fun ht => not_congr
    (regular_trace_iff hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) hn ht)

theorem singular_eq_inverse (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hn : Admissible (-(γ+ν₀)) ν₀ n) :
    singular u = {t | 0 < t ∧ ∀ B ≥ (0:ℝ), ¬ Inverse (u t) (-(γ+ν₀)) (n+1) B} := by
  ext t
  simp only [singular,mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  rw [regular_inverse_iff hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) hn ht]
  simp

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
