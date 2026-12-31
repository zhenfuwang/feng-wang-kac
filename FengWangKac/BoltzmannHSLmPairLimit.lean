import FengWangKac.BoltzmannHSLmRadial

/-! # Convergence of the full compensated pair integral at every time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Packets (variation meanPair)

def testRate (b : Angular) (γ : ℝ) (ψ f : Velocity → ℝ) :=
  meanPair (variation b γ ψ) (velocityLaw f) (velocityLaw f)

namespace Scheme

theorem rate_bound (S : Scheme b γ f) (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K)
    (n : ℕ) (ht : 0 ≤ t) :
    ‖testRate (S.law n) (exponent γ n) ψ (S.path n t)‖ ≤ 1 + S.weakBudget K := by
  have hf := S.densities n ht
  rw [testRate,hf.pair,← hf.pair_mass]
  exact cost_test (Packets.variation_meas _ _ hd.continuous) hf.pair_int hf.pair_nonneg
    (S.variation_square hd hK n ht)

namespace Limit
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem pair_ae (ht : 0 ≤ t) :
    ∀ᵐ p ∂volume, Tendsto (fun n =>
      product (S.path (φ n) t) (S.path (φ n) t) p) atTop (𝓝 (product (u t) (u t) p)) := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.pointwise t ht),
    Measure.quasiMeasurePreserving_snd.ae (h.pointwise t ht)] with p ha hb
  exact ha.mul hb

theorem tested (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) (ht : 0 ≤ t) :
    Integrable (fun p => variation b γ ψ p * product (u t) (u t) p) ∧
      Tendsto (fun n => testRate (S.law (φ n)) (exponent γ (φ n)) ψ (S.path (φ n) t))
        atTop (𝓝 (testRate b γ ψ (u t))) := by
  have hf := h.density t ht
  unfold testRate
  simp_rw [fun n => (S.densities (φ n) ht).pair,hf.pair]
  exact test_limit (V := fun n => product (S.path (φ n) t) (S.path (φ n) t))
    (H := fun n => variation (S.law (φ n)) (exponent γ (φ n)) ψ)
    (K := S.weakBudget K) (fun n => (S.densities (φ n) ht).pair_int)
    (fun n => (S.densities (φ n) ht).pair_nonneg)
    (fun n => (S.densities (φ n) ht).pair_mass) hf.pair_int hf.pair_mass (h.pair_ae ht)
    (fun n => Packets.variation_meas _ _ hd.continuous)
    (ae_of_all _ fun p => (S.variation_limit hd hK p).comp h.strict.tendsto_atTop)
    (fun n => S.variation_square hd hK (φ n) ht)

end Limit
end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
