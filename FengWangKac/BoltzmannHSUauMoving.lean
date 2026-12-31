import FengWangKac.BoltzmannHSUauTaylor

/-! # Differentiating the comparison along linear reference perturbations -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
def line (x q t s : ℝ) := x + (s-t)*q

theorem line_self (x q t : ℝ) : line x q t t = x := by simp [line]
theorem line_sub (x q t s : ℝ) : line x q t s - x = (s-t)*q := by simp [line]

theorem Mixture.penalty_deriv (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K L)
    (ht : 0 ≤ t) (M τ x : ℝ) :
    HasDerivWithinAt (fun s => average (A₀.mix s) ψ (penalty M τ x))
      (-response (A₀.mix t) ψ (full b γ) (active M τ x)) (Ici 0) t := by
  have h := A₀.chain hp ht (active_slice M τ x).neg (penalty_right M τ x)
  simp only [response,neg_mul,integral_neg] at h
  exact h

theorem Mixture.reference_slope (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K L)
    (hM : 0 < M) (hl : 0 < τ) (ht : 0 ≤ t) (x q : ℝ) :
    Tendsto (fun s => (s-t)⁻¹ *
        (average (A₀.mix s) ψ (penalty M τ (line x q t s)) - average (A₀.mix s) ψ (penalty M τ x)))
      (𝓝[Ici 0 \ {t}] t) (𝓝 (q * average (A₀.mix t) ψ (sensitivity M τ x))) := by
  let X (s : ℝ) := average (A₀.mix s) ψ (penalty M τ (line x q t s)) -
    average (A₀.mix s) ψ (penalty M τ x)
  let Y (s : ℝ) := average (A₀.mix s) ψ (sensitivity M τ x)
  have hY : Tendsto (fun s => q * Y s) (𝓝[Ici 0 \ {t}] t) (𝓝 (q * Y t)) :=
    ((A₀.continuous_average hp (sensitivity_slice M τ x) t ht).mono
      diff_subset).tendsto.const_mul q
  have hv : Tendsto (fun s => (τ⁻¹+M⁻¹) * ‖q‖ * ‖q‖ * ‖s-t‖)
      (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[Ici 0 \ {t}] t) (𝓝 t)).sub_const t).norm.const_mul
          ((τ⁻¹+M⁻¹)*‖q‖*‖q‖))
  have he : Tendsto (fun s => (s-t)⁻¹ * X s - q * Y s) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst := sub_ne_zero.mpr (show s ≠ t from hs.2)
    have hh := hp.penalty_taylor (A₀.mix s) hM hl x (line x q t s)
    rw [line_sub,norm_mul] at hh
    rw [show (s-t)⁻¹ * X s - q * Y s =
      (s-t)⁻¹ * (X s - ((s-t)*q) * Y s) by field_simp,norm_mul,norm_inv]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ‖s-t‖⁻¹)).trans_eq
      (by have h' := norm_ne_zero_iff.mpr hst; field_simp)
  simpa only [sub_add_cancel,zero_add] using he.add hY

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
