import FengWangKac.BoltzmannSliceBoundPersistence
import FengWangKac.BoltzmannFocusInverse

/-! # A single-time obstruction outside intervals of persistent bursts -/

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

theorem trace_forces_persistence (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T)
    (hB : Burst (S.path ∘ φ) T) (h : Trace (u T) κ n) :
    Persistent (S.path ∘ φ) T := by
  obtain ⟨hn,j,hj,p,hp⟩ := hn
  have hu : κ < 3 := hj.1.trans hj.2
  have hν : ν₀ < 1 := by linarith only [he,hk,S.soft.1]
  have hk' : 0 < κ := by linarith
  have hw := Kato.window hl hb hν hk hu.le he ht h
  exact persistent hl hb (by linarith only [he] : γ+κ = -ν₀) hk' hj
    (CapMass.regular_interval hl hb hν he hk' hj.1 p hn hp hw) hB

def FiniteHeight (f : Velocity → ℝ) : Prop :=
  ∃ M ≥ (0:ℝ), ∀ᵐ v ∂volume, f v ≤ M

theorem height_if_no_burst (hl : S.Limit φ u) (ht : 0 < T)
    (hB : ¬ Burst (S.path ∘ φ) T) : FiniteHeight (u T) := by
  obtain ⟨d,hd,M,hM,h⟩ := local_bound hl ht hB
  exact ⟨M,hM.le,h _ (mem_ball_self hd)⟩

theorem finite_height_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T)
    (hp : ¬ Persistent (S.path ∘ φ) T) :
    FiniteHeight (u T) ↔ ¬ Burst (S.path ∘ φ) T := by
  refine ⟨?_,height_if_no_burst hl ht⟩
  rintro ⟨M,hM,hm⟩ hB
  have hg := CapMass.of_bounded (hl.density _ ht.le) hm hM (le_refl (3:ℝ))
  exact hp (trace_forces_persistence hl hb he hk hn ht hB
    (hg.trace hl ht.le (by linarith : 0 < κ) (by linarith only [he,hb.exponent.1,S.soft.1]) n))

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
