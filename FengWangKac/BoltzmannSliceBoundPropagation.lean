import FengWangKac.BoltzmannSliceBoundBarrier
import FengWangKac.BoltzmannSliceBoundDrift

/-! # One bounded time slice propagates across an interval of improved ball mass -/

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

theorem propagate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+κ = -ν₀) (hk : 0 < κ) (hj : j ∈ Ioo κ 3) (hK : 0 < K)
    (hs : 0 ≤ s) (hg : ∀ t ∈ Icc s T, CapMass.Growth (u t) 0 K j) (U : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, ∀ τ ∈ Icc s T,
      (∀ v, S.path (φ n) τ v ≤ U) → ∀ t ∈ Icc τ T, ∀ v, S.path (φ n) t v ≤ B := by
  obtain ⟨m,d,hd,h⟩ := drift S hb he hk hj hK
  let M := |m|+|U|+1
  have hm : m ≤ M := by unfold M; linarith [le_abs_self m,abs_nonneg U]
  have hU : U < M := by unfold M; linarith [le_abs_self U,abs_nonneg m]
  have hM : 0 < M := by unfold M; positivity
  have hB := mul_pos (exp_pos (d*T)) hM
  obtain ⟨δ,hδ,hq⟩ := h _ hB.le
  refine ⟨_,hB,?_⟩
  filter_upwards [uniform_distance hl hδ T] with n hn τ hτ hi
  have ht : τ ∈ Icc 0 T := ⟨hs.trans hτ.1,hτ.2⟩
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) T (ht.1.trans ht.2)
  refine barrier hu (S.first_law (φ n)).folded (S.kinetic _) ht hM hd.le
    (fun v => (hi v).trans_lt hU) ?_
  intro t hr v hv hm' hB'
  have ht' := ht.1.trans hr.1.le
  exact hq (φ n) t ht' (u t) (hl.density t ht') (hn t ⟨ht',hr.2⟩)
    (hg t ⟨hτ.1.trans hr.1.le,hr.2⟩) v hv (hm.trans hm') hB'

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
