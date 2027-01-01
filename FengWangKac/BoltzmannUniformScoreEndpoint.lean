import FengWangKac.BoltzmannUniformScoreLimit
import FengWangKac.BoltzmannUniformScoreIntervals
import FengWangKac.BoltzmannWeightedEndpointLimit

/-! # Uniform constants for the weighted endpoint potentials -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace UniformScore
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

open Fisher.PowerWeight PolynomialLimit
variable (j₀ : ℕ)
open Fisher.LocalCap.Nested.Endpoint.Polynomial WeightedEndpoint

theorem global_scheme (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ R > (0:ℝ), ∀ n, ∀ t ≥ 0, ∀ x,
      Expected volume (potential j₀ (FisherAt (S.path n t)) x ν₀)
        (R*(1+PolynomialLimit.dissipation (j₀+21) S n t)) ∧
      Expected volume (potential j₀ (S.path n t) x (2+ν₀))
        (R*(1+PolynomialLimit.dissipation (j₀+21) S n t)) := by
  obtain ⟨K,_,hk⟩ := S.moments 2
  let B := max K (Fisher.information f)
  obtain ⟨N,h⟩ := endpoint j₀ hb hu B (Fisher.cubicCap f)
  obtain ⟨I,hI,hi⟩ := uniform N S hb
  obtain ⟨M,hM,hm⟩ := S.moments (j₀+1)
  obtain ⟨R,hR,hr⟩ := h I hI M hM
  refine ⟨R,hR,fun n t ht x => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have h₂ : Expected volume (Relaxation.weight 2 (S.path n t)) B :=
    ⟨Relaxation.weight_int hs (by decide),(hk n t ht).trans (le_max_left _ _)⟩
  have h₃ : Expected volume (Relaxation.weight (j₀+1) (S.path n t)) M :=
    ⟨Relaxation.weight_int hs (Nat.succ_pos _),hm n t ht⟩
  have hd := dominates (j₀+21) hs (S.kinetic n) hb.folded (Partial.Dominates.of_scheme S n)
  obtain ⟨ha,hb'⟩ := hr (S.kinetic n) hs h₂ (S.cubic n ht)
    ((S.information n ht).trans (le_max_right _ _)) (hi n t ht) h₃ x
  have he := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hd) hR.le
  exact ⟨ha.trans he,hb'.trans he⟩

/-- Control of both endpoint potentials on any slice with finite lower
dissipation cost. The same subsequence works for every velocity center. -/
theorem all_bounds (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ R > (0:ℝ), ∀ t > 0, limitCost (j₀+21) S φ t ≠ ⊤ → ∀ x,
      Expected volume (WeightedEndpoint.gradientCost j₀ (canonical (u t)) x ν₀) (R*WeightedEndpoint.major j₀ S φ t) ∧
      Expected volume (potential j₀ (u t) x (2+ν₀)) (R*WeightedEndpoint.major j₀ S φ t) := by
  obtain ⟨R,hR,hr⟩ := global_scheme j₀ S hb hu
  refine ⟨R,hR,?_⟩
  intro t ht hc x
  have hx (n) := hr (φ n) t ht.le x
  have hh := cost_frequently (j₀+21) S ht hc
  have he (n : ℕ) (hn : PolynomialLimit.dissipation (j₀+21) S (φ n) t ≤
      1+(limitCost (j₀+21) S φ t).toReal) :
      R*(1+PolynomialLimit.dissipation (j₀+21) S (φ n) t) ≤ R*WeightedEndpoint.major j₀ S φ t := by
    apply mul_le_mul_of_nonneg_left _ hR.le
    unfold WeightedEndpoint.major
    linarith only [hn]
  refine ⟨gradient_lsc j₀ hl ht.le (hl.canonical_slice ht.le)
    (mul_pos hR (major_pos _ _ _ _)).le (hh.mono fun n hn => ?_),
    mass_lsc j₀ hl ht.le (fun n => (hx n).2.integrable)
      (hh.mono fun n hn => (hx n).2.trans (he n hn))⟩
  have heq : (fun v => ‖S.gradients φ t n v‖^2) = FisherAt (S.path (φ n) t) :=
    funext (half_eq (S.positive _ ht.le))
  rw [WeightedEndpoint.gradientCost,heq]
  exact (hx n).1.trans (he n hn)

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
