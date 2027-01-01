import FengWangKac.BoltzmannTraceLocalTrade

/-! # A cycle of unweighted criteria from quantiles to critical pressure -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

open CriticalTrace LorentzTrace

theorem Plan.regular (p : Plan κ ν₀) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (ht : 0 < T)
    (h : Trade (u T) κ 0 p.index) : LocallyBounded u T :=
  (Superlevel.regular_def ht).mp ((Superlevel.trade_at hl hb he hk ht p.exponents).mp
    (p.upgrade hl hb hk he ht h))

theorem zero_weight (f : Velocity → ℝ) : Relaxation.weight 0 f = f := by
  funext v
  simp [Relaxation.weight]

theorem lorentz_zero (hf : Density f) (h : Lorentz f κ n q) : Lorentz f κ 0 q := by
  obtain ⟨L,hL,hs⟩ := h
  refine ⟨L,⟨hL.nn,?_⟩,hs⟩
  intro i
  rw [zero_weight]
  refine (measure_mono ?_).trans (hL.dist i)
  intro v hv
  exact lt_of_lt_of_le (show L i < f v from hv)
    (le_mul_of_one_le_left (hf.nonneg _) (one_le_pow₀ (bracket_ge_one v)))

theorem Plan.lorentz (p : Plan κ ν₀) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (ht : 0 < T)
    (h : LocallyBounded u T) :
    Lorentz (u T) κ 0 (CriticalTrace.index p.index) := by
  have hu : κ < 3 := by linarith [hb.exponent.1,S.soft.1]
  exact lorentz_zero (hl.density _ ht.le) (from_height hl ht.le hu
    (one_pos.trans (index_gt p.index_pos)) (show 0 < 1 by omega)
    ((Superlevel.smooth_iff hl hb (by linarith) ht).mp ((Superlevel.regular_def ht).mpr h)))

theorem summed_zero (hf : Density f) (hk : 2 ≤ κ) (hm : 0 < m)
    (h : Lorentz f κ 0 (index m)) : Summed f κ 0 (index m) :=
  h.summed hf (by rw [zero_weight]; exact hf.integrable) hk (index_gt hm).le

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
