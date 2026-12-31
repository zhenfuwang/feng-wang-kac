import FengWangKac.BoltzmannSliceBoundSingular

/-! # Critical tests characterize the full singular set of a viscosity limit -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

open LocalMass LocalMass.Kato LocalMass.Kato.InteriorTrace

theorem singular_eq_inverse (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀)
    (hn : Admissible (-(γ+ν₀)) ν₀ n) :
    singular u = {t | 0 < t ∧ ∀ B ≥ (0:ℝ), ¬ Inverse (u t) (-(γ+ν₀)) (n+1) B} := by
  rw [singular_eq_height hl hb hc he]
  ext t
  simp only [mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  rw [height_inverse hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) hn ht
    (nonpersistent S φ hb hc he t)]
  simp

theorem singular_eq_trace (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀)
    (hn : Admissible (-(γ+ν₀)) ν₀ n) :
    singular u = {t | 0 < t ∧ ¬ Trace (u t) (-(γ+ν₀)) n} := by
  rw [singular_eq_height hl hb hc he]
  ext t
  simp only [mem_setOf_eq]
  refine and_congr_right fun ht => ?_
  rw [height_trace hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) hn ht
    (nonpersistent S φ hb hc he t)]

theorem dichotomy (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀)
    (hn : Admissible (-(γ+ν₀)) ν₀ n) (ht : T ∈ singular u) :
    Diverges (u T) (-(γ+ν₀)) ∨ Escape (u T) (-(γ+ν₀)) n := by
  rw [singular_eq_height hl hb hc he] at ht
  exact (unbounded_alternative hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) hn ht.1 ht.2).imp_right
    (fun h => h.resolve_right (nonpersistent S φ hb hc he T))

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
