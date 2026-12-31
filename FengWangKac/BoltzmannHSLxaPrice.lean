import FengWangKac.BoltzmannHSLxaPower

/-! # A uniform entropy price with an arbitrarily small Fisher and moment coefficient -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

open Continuation
variable {seq : ℕ → Velocity → ℝ}
variable {T₀ M₀ : ℝ} {w₀ : Velocity} {J₀ : ℕ → ℝ}

theorem quadratic_price (hδ : 0 < δ) (hε : 0 < ε) (K : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : Velocity,
      K * (1+‖v‖^2) ≤ A + ε * bracket v ^ (2+δ) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (K/ε)))
  refine ⟨|K| * R^2,by positivity,fun v => ?_⟩
  rw [← bracket_sq]
  have hp := bracket_pos v
  rcases le_total R (bracket v) with h|h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [Real.rpow_add hp,Real.rpow_two]
    have hl := (div_le_iff₀ hε).mp (hR _ h)
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ hp.le h 2)
    (sq_nonneg _) (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

private theorem log_limit {x : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    log x ≤ 2 * |log (ε/2)| + ε * √x := by
  have h : log (ε/2 * √x) ≤ ε/2 * √x :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  rw [log_mul (by positivity) (by positivity),log_sqrt hx.le] at h
  linarith only [h,neg_le_abs (log (ε/2))]

theorem thermal_price (hδ : 0 < δ) (hε : 0 < ε) (hT : 0 < T₀) (w : Velocity) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Velocity, ∀ x ≥ (0:ℝ),
      |x * log (x / thermal T₀ w v)| ≤
        C * (x + thermal T₀ w v) + ε * (x * √x + bracket v^(2+δ) * x) := by
  obtain ⟨K,hK⟩ := Viscosity.thermal_test hT w
  obtain ⟨A,hA,ha⟩ := quadratic_price hδ hε K
  let C := 1 + (2 * |log (ε/2)| + A)
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  refine ⟨C,hc',fun v x hx => ?_⟩
  have hp := (thermal_density hT w).pos v
  have hq := bracket_pos v
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,abs_zero]
    positivity
  have hl : log (thermal T₀ w v / x) ≤ thermal T₀ w v / x :=
    (Real.log_le_sub_one_of_pos (div_pos hp h)).trans (sub_le_self _ zero_le_one)
  rw [log_div hp.ne' h.ne'] at hl
  have hm : -log (thermal T₀ w v) ≤ A + ε * bracket v ^ (2+δ) :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans ((hK.bound v).trans (ha v)))
  have ht := le_mul_of_one_le_left hp.le hc
  rw [log_div h.ne' hp.ne',abs_le]
  constructor
  · linarith only [(le_div_iff₀ h).mp hl,ht,mul_nonneg hc' hx,
      show 0 ≤ ε * (x * √x + bracket v^(2+δ) * x) by positivity]
  have he : log x - log (thermal T₀ w v) ≤ C + ε * √x + ε * bracket v^(2+δ) := by
    unfold C
    linarith only [log_limit h hε,hm]
  linarith only [mul_le_mul_of_nonneg_left he hx,mul_nonneg hc' hp.le]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
