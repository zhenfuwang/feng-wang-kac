import FengWangKac.BoltzmannSharpGapMinimal

/-! # Selecting sparse regular sample times through the second critical line -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

theorem support (hc : IsCompact E₀) (he : E₀ ⊆ Ioi 0) :
    ∃ T > (0:ℝ), ∃ a > (0:ℝ), E₀ ⊆ Icc a T := by
  obtain ⟨M,hM⟩ := hc.bddAbove
  obtain ⟨a,ha,hh⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl (x := 0)
    (show (0:ℝ) ∉ E₀ from fun h => lt_irrefl (0:ℝ) (he h))
  refine ⟨max M 1,lt_max_of_lt_right one_pos,a,ha,fun t ht => ⟨?_,
    (hM ht).trans (le_max_left _ _)⟩⟩
  by_contra! he'
  exact hh (show t ∈ ball (0:ℝ) a by
    simpa [Real.dist_eq,abs_of_pos (show 0 < t from he ht)]) ht

theorem sparse (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 ≤ γ+2*ν₀) :
    ∃ F, Schedule (singular u) (smoothTimes u) F ∧
    Tendsto (fun n => ((F n).card : ℝ)*(stepSize 1 n)^((-2-γ-ν₀)/ν₀)) atTop (𝓝 0) := by
  have hk := TailRegularity.compact hl hb hc.le
  have hp : singular u ⊆ Ioi 0 := fun _ ht => ht.1
  obtain ⟨T,hT,a,ha,h⟩ := support hk hp
  have hh : volume (singular u) = 0 ∧ Fine (singular u) ((-2-γ-ν₀)/ν₀) T := by
    rcases he.eq_or_lt with e|e
    · have hz := WeightedEndpoint.singular_null hl hb e.symm
      rw [show -2-γ-ν₀ = ν₀ by linarith,div_self hb.exponent.1.ne']
      exact ⟨hz,fine_null hk hz T⟩
    obtain ⟨σ,k,H⟩ := Balance.make S.soft hc e
    rw [show -2-γ-ν₀ = σ by linarith [H.sum]]
    exact ⟨(singular_bounds H hb hl).2.1,fine H hb hl hT.le⟩
  obtain ⟨F,hf⟩ := schedule hk hp (regular_samples hh.1)
  exact ⟨F,hf,hf.count hp (regular_samples hh.1) hh.2 hT.le ha h⟩

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
