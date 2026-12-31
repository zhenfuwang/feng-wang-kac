import FengWangKac.BoltzmannHSUavLocation

/-! # The regularized comparison functional and its directional drift -/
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
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
def value (Λ₀ : DeFinetti Y I) (g : Velocity → ℝ) (M τ : ℝ) (f : Velocity → ℝ) :=
  ∫ y, average Λ₀ (zoom g y) (penalty M τ (f y))

def direction (Λ₀ : DeFinetti Y I) (g : Velocity → ℝ) (W : Rate) (M τ : ℝ)
    (f q : Velocity → ℝ) :=
  ∫ y, drift Λ₀ (zoom g y) W M τ (f y) (q y)

theorem average_nonneg (Λ₀ : DeFinetti Y I) (hl : 0 < τ) (M x : ℝ) (ψ : Velocity → ℝ) :
    0 ≤ average Λ₀ ψ (penalty M τ x) :=
  integral_nonneg fun _ => penalty_nonneg hl _ _ _

theorem SmoothProbe.average_bound (hp : SmoothProbe ψ K L) (Λ₀ : DeFinetti Y I)
    (hM : 0 < M) (hl : 0 < τ) (x : ℝ) :
    ‖average Λ₀ ψ (penalty M τ x)‖ ≤ |x| := by
  rw [Real.norm_of_nonneg (average_nonneg Λ₀ hl _ _ _)]
  refine (integral_mono (hp.average_int Λ₀ (penalty_slice M τ x)) (integrable_const |x|)
    fun ξ => (penalty_le hM hl x (hp.scalar_range (Λ₀.density ξ)).1).trans
      (max_le (abs_nonneg x) (le_abs_self x))).trans_eq ?_
  simp

theorem Localizer.value_int (hg : Localizer g K L) (Λ₀ : DeFinetti Y I)
    (hM : 0 < M) (hl : 0 < τ) (hf : Measurable f) (hi : Integrable f) :
    Integrable (fun y => average Λ₀ (zoom g y) (penalty M τ (f y))) :=
  hi.abs.mono' (average_meas Λ₀ hg.meas hf (penalty_cont M τ)).aestronglyMeasurable
    (ae_of_all _ fun y => (hg.probe y).average_bound Λ₀ hM hl _)

theorem Localizer.value_lip (hg : Localizer g K L) (Λ₀ : DeFinetti Y I)
    (hM : 0 < M) (hl : 0 < τ) (hf : Measurable f) (hi : Integrable f) (hh : Measurable h)
    (hj : Integrable h) : ‖value Λ₀ g M τ f - value Λ₀ g M τ h‖ ≤ velocityL1 f h := by
  rw [value,value,← integral_sub (hg.value_int Λ₀ hM hl hf hi) (hg.value_int Λ₀ hM hl hh hj)]
  exact norm_integral_le_of_norm_le (hi.sub' hj).abs (ae_of_all _ fun y =>
    ((hg.probe y).penalty_lip Λ₀ M τ (h y) (f y)).trans_eq (Real.norm_eq_abs _))

theorem average_sensitivity (Λ₀ : DeFinetti Y I) (M τ x : ℝ) (ψ : Velocity → ℝ) :
    ‖average Λ₀ ψ (sensitivity M τ x)‖ ≤ 1 := by
  exact (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ξ =>
    (Real.norm_of_nonneg (sensitivity_range M τ x (scalar ψ (Λ₀.f ξ))).1).le.trans
      (sensitivity_range _ _ _ _).2)).trans_eq (by simp)

theorem SmoothProbe.drift_bound (hp : SmoothProbe ψ K L) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ)
    (hM : 0 < M) (hl : 0 < τ) (x q : ℝ) :
    ‖drift Λ₀ ψ (full b γ) M τ x q‖ ≤ |q| + τ⁻¹ * |x| * cost b K I := by
  unfold drift
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_eq_abs q]
    exact mul_le_of_le_one_right (abs_nonneg _) (average_sensitivity _ _ _ _ _)
  exact hp.response_bound Λ₀ hb hγ (by positivity) (fun y hy =>
    (Real.norm_of_nonneg (active_range _ _ _ _).1).le.trans (active_bound hM hl x hy.1))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
