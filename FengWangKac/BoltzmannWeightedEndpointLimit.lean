import FengWangKac.BoltzmannWeightedEndpointLower

/-! # A locally integrable envelope for the weighted endpoint potentials -/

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

def major (S : Scheme b γ f) (φ : ℕ → ℕ) (t : ℝ) :=
  2+(limitCost (j₀+21) S φ t).toReal

theorem major_pos (S : Scheme b γ f) (φ : ℕ → ℕ) (t : ℝ) : 0 < major j₀ S φ t :=
  add_pos_of_pos_of_nonneg zero_lt_two ENNReal.toReal_nonneg

theorem major_measurable (S : Scheme b γ f) (φ : ℕ → ℕ) :
    Measurable (major j₀ S φ) :=
  measurable_const.add (limit_meas _ S φ).ennreal_toReal

theorem major_integrable (S : Scheme b γ f) (φ : ℕ → ℕ) (ht : 0 ≤ T) :
    IntegrableOn (major j₀ S φ) (Ioc 0 T) := by
  obtain ⟨B,_,hh⟩ := time_budget (j₀+21) S φ ht
  exact (integrableOn_const (C := (2:ℝ)) measure_Ioc_lt_top.ne).add hh.integrable

/-- Control of both endpoint potentials on any slice with finite lower
dissipation cost. The same subsequence works for every velocity center. -/
theorem bounds (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (T : ℝ) :
    ∃ R > (0:ℝ), ∀ t ∈ Ioc 0 T, limitCost (j₀+21) S φ t ≠ ⊤ → ∀ x,
      Expected volume (gradientCost j₀ (canonical (u t)) x ν₀) (R*major j₀ S φ t) ∧
      Expected volume (potential j₀ (u t) x (2+ν₀)) (R*major j₀ S φ t) := by
  obtain ⟨R,hR,hr⟩ := scheme j₀ S hb hu T
  refine ⟨R,hR,?_⟩
  intro t ht hc x
  have hx (n) := hr (φ n) t (Ioc_subset_Icc_self ht) x
  have hh := cost_frequently (j₀+21) S ht.1 hc
  have he (n : ℕ) (hn : PolynomialLimit.dissipation (j₀+21) S (φ n) t ≤
      1+(limitCost (j₀+21) S φ t).toReal) :
      R*(1+PolynomialLimit.dissipation (j₀+21) S (φ n) t) ≤ R*major j₀ S φ t := by
    apply mul_le_mul_of_nonneg_left _ hR.le
    unfold major
    linarith only [hn]
  refine ⟨gradient_lsc j₀ hl ht.1.le (hl.canonical_slice ht.1.le)
    (mul_pos hR (major_pos _ _ _ _)).le (hh.mono fun n hn => ?_),
    mass_lsc j₀ hl ht.1.le (fun n => (hx n).2.integrable)
      (hh.mono fun n hn => (hx n).2.trans (he n hn))⟩
  have heq : (fun v => ‖S.gradients φ t n v‖^2) = FisherAt (S.path (φ n) t) :=
    funext (half_eq (S.positive _ ht.1.le))
  rw [gradientCost,heq]
  exact (hx n).1.trans (he n hn)

theorem joint (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hT : 0 ≤ T) :
    ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 < H t) ∧ IntegrableOn H (Ioc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x,
        Expected volume (gradientCost j₀ (canonical (u t)) x ν₀) (H t) ∧
        Expected volume (potential j₀ (u t) x (2+ν₀)) (H t) := by
  obtain ⟨R,hR,h⟩ := bounds j₀ hl hb hu T
  refine ⟨fun t => R*major j₀ S φ t, (major_measurable _ _ _).const_mul _,
    fun t => mul_pos hR (major_pos _ _ _ _), (major_integrable _ S φ hT).const_mul _,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,finite_cost (j₀+21) S φ hT] with t ht hc
  exact h t ht hc

end WeightedEndpoint
end Continuation.Viscosity
end FengWangKac.Boltzmann
