import FengWangKac.BoltzmannWeightedCapEndpoint
import FengWangKac.BoltzmannWeightedDissBudget
import FengWangKac.BoltzmannHSEabScheme

/-! # Uniform weighted endpoint bounds on the approximating trajectories -/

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
namespace WeightedEndpoint

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
open Fisher.LocalCap
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open PolynomialLimit
variable {x : Velocity}
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

theorem dominates (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : b.Folded) (hd : Partial.Dominates b b' Y) :
    Retained.diss j₀ b γ f ≤ Retained.diss j₀ b' γ f := by
  obtain ⟨hi,he⟩ := bill_rate j₀ hf hb hγ
  obtain ⟨hi',he'⟩ := bill_rate j₀ hf hd.folded hγ
  rw [← he,← he']
  refine integral_mono hi hi' fun e =>
    mul_le_mul_of_nonneg_right ?_ (Retained.cost_nonneg j₀ hf.density _)
  by_cases hz : speed e.1 = 0
  · simp [full,isotropic,hz]
  rw [full_eq hz,full_eq hz]
  exact mul_le_mul_of_nonneg_left (hd.lower _) (Real.rpow_nonneg (speed_nonneg _) _)

/-- The polynomial degree used for the integrated cost is independent of the
angular exponent and of the time interval. -/
theorem scheme (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (T : ℝ) :
    ∃ R > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, ∀ x,
      Expected volume (potential j₀ (FisherAt (S.path n t)) x ν₀)
        (R*(1+PolynomialLimit.dissipation (j₀+21) S n t)) ∧
      Expected volume (potential j₀ (S.path n t) x (2+ν₀))
        (R*(1+PolynomialLimit.dissipation (j₀+21) S n t)) := by
  obtain ⟨K,_,hk⟩ := S.moments 2
  let B := max K (Fisher.information f)
  obtain ⟨N,h⟩ := endpoint j₀ hb hu B (Fisher.cubicCap f)
  obtain ⟨I,hI,hi⟩ := weighted_info N S T
  obtain ⟨M,hM,hm⟩ := S.moments (j₀+1)
  obtain ⟨R,hR,hr⟩ := h I hI M hM
  refine ⟨R,hR,fun n t ht x => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht.1
  have h₂ : Expected volume (Relaxation.weight 2 (S.path n t)) B :=
    ⟨Relaxation.weight_int hs (by decide),(hk n t ht.1).trans (le_max_left _ _)⟩
  have h₃ : Expected volume (Relaxation.weight (j₀+1) (S.path n t)) M :=
    ⟨Relaxation.weight_int hs (Nat.succ_pos _),hm n t ht.1⟩
  have hd := dominates (j₀+21) hs (S.kinetic n) hb.folded (Partial.Dominates.of_scheme S n)
  obtain ⟨ha,hb'⟩ := hr (S.kinetic n) hs h₂ (S.cubic n ht.1)
    ((S.information n ht.1).trans (le_max_right _ _)) (hi n t ht) h₃ x
  have he := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hd) hR.le
  exact ⟨ha.trans he,hb'.trans he⟩

end WeightedEndpoint
end Continuation.Viscosity
end FengWangKac.Boltzmann
