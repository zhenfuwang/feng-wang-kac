import FengWangKac.BoltzmannSuperlevelSingular
import FengWangKac.BoltzmannLorentzTraceGlobal

/-! # Critical concentration and Lorentz tests for every supercritical singular time -/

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
open CriticalTrace LorentzTrace

theorem trade_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T)
    (hi : CriticalTrace.Indices κ ν₀ n m) :
    Trade (u T) κ n m ↔ T ∈ smoothTimes u := by
  rw [regular_def ht,regular_power_iff hl hb he hk ht]
  refine ⟨trade_gain hl hb he hk ht hi,?_⟩
  rintro ⟨j,hj,K,hK⟩
  exact of_trace (hK.trace hl ht.le (by linarith) hj n) m

theorem summed_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T)
    (hi : CriticalTrace.Indices κ ν₀ n m) :
    Summed (u T) κ n (index m) ↔ T ∈ smoothTimes u := by
  rw [← trade_at hl hb he hk ht hi]
  refine ⟨fun h => h.thin.trade (hl.density _ ht.le) (by linarith) (hi.pos hk),fun h => ?_⟩
  obtain ⟨j,hj,K,hK⟩ := trade_gain hl hb he hk ht hi h
  exact from_growth hl ht.le hK (by linarith) hj hi.1 (one_pos.trans (index_gt (hi.pos hk)))

theorem thin_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T)
    (hi : CriticalTrace.Indices κ ν₀ n m) :
    Thin (u T) κ n m ↔ T ∈ smoothTimes u := by
  exact ⟨fun h => (trade_at hl hb he hk ht hi).mp
    (h.trade (hl.density _ ht.le) (by linarith) (hi.pos hk)),
    fun h => ((summed_at hl hb he hk ht hi).mpr h).thin⟩

theorem lorentz_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T)
    (hi : CriticalTrace.Indices κ ν₀ n m) :
    Lorentz (u T) κ n (index m) ↔ T ∈ smoothTimes u := by
  have hu : κ < 3 := by linarith only [he,S.soft.1,hb.exponent.1]
  refine ⟨fun h => ?_,fun h => from_height hl ht.le hu
    (one_pos.trans (index_gt (hi.pos hk))) hi.1
    ((smooth_iff hl hb (by linarith only [he,hk]) ht).mp h)⟩
  obtain ⟨M,_,hh⟩ := hl.moment n hi.1
  exact (summed_at hl hb he hk ht hi).mp
    (h.summed (hl.density _ ht.le) (hh _ ht.le).integrable hk (index_gt (hi.pos hk)).le)

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
