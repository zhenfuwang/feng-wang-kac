import FengWangKac.BoltzmannHSLxsStable

/-! # Concentration of the projected law at the initial state -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

theorem observed_initial (B : Mixture b γ f I U) (p : Observable) :
    ∀ᵐ ω ∂(B.mix 0).μ, scalar p.ψ ((B.mix 0).f ω) = scalar p.ψ f := by
  let Y ω := scalar p.ψ ((B.mix 0).f ω)
  let z := scalar p.ψ f
  have hp (n : ℕ) : (∫ ω, Y ω ^ n ∂(B.mix 0).μ) = z^n :=
    (B.powers p.regular le_rfl n).trans
      ((expect_congr (B.hier.initial n) (tensorDensity p.ψ)).trans
        (Comparison.tensor_test p.ψ f n))
  have hi (n : ℕ) : Integrable (fun ω => Y ω ^ n) (B.mix 0).μ :=
    p.regular.average_int (B.mix 0) (continuous_id.pow n)
  have hi' : Integrable Y (B.mix 0).μ := by simpa using hi 1
  have hp' : (∫ ω, Y ω ∂(B.mix 0).μ) = z := by simpa using hp 1
  have he : (∫ ω, (Y ω - z)^2 ∂(B.mix 0).μ) = 0 := by
    simp only [sub_sq]
    have hv : Integrable (fun ω => Y ω ^ 2 - 2 * Y ω * z) (B.mix 0).μ :=
      (hi 2).sub ((hi'.const_mul 2).mul_const z)
    rw [integral_add hv (integrable_const _),
      integral_sub (hi 2) ((hi'.const_mul 2).mul_const z),integral_mul_const,
      integral_const_mul,hp,hp',integral_const]
    simp
    ring
  have hh := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (Y ω-z))
    (show Integrable (fun ω => (Y ω-z)^2) (B.mix 0).μ by
      simp only [sub_sq]
      exact ((hi 2).sub ((hi'.const_mul 2).mul_const z)).add (integrable_const _))).mp he
  filter_upwards [hh] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

theorem projected_initial (B : Mixture b γ f I U) (hM : Budget U T M)
    (P : Fin k → Observable) :
    ∀ᵐ ω ∂(projected B hM P).μ 0, (projected B hM P).Y 0 ω = sample P f := by
  filter_upwards [ae_all_iff.mpr (fun i => observed_initial B (P i))] with ω hω
  exact funext hω

end Transport
end FengWangKac.Boltzmann
