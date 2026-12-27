import FengWangKac.BoltzmannTiltFinite

/-! # A criterion for the short-time cubic logarithmic bound and all marginal estimates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

/-- The pair likelihood can depend on the population but is fixed on its observation interval. -/
def Approximations (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ)
    (T a₀ C₀ a L B L₁ B₁ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ Q : Pair → ℝ, Trial n b γ f Q a₀ C₀ a L B L₁ B₁ ∧
    ∀ t ∈ Icc (0:ℝ) (duration n T),
      ReferenceError (mixture f Q (speed n L*t)) (u t) (scalePow n (-770)) (scalePow n (-979))

theorem criterion (hγ : VerySoft γ) (hb : PowerAngles b₀ β ν₀ θ L₂ L₃)
    (hf : LogSlice f c C a A L₀) (hu : ShortReference u₀ T₀ c₁ A₁)
    (hC : C ≤ C₀) (hr : 0 < a₀) (hr' : a₀ ≤ 1) (hr'' : a₀ ≤ a/2)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁)
    (he : Approximations b₀ γ f u₀ T₀ a₀ C₀ a L B L₁ B₁) :
    ∃ D > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      FiniteRate (fun t => hf.datum.solution hn hb.folded hγ.nonpos t) u₀ (duration n T₀)
        (D * shortFactor n) := by
  have hg := enlarge hf hC
  obtain ⟨P,hP,hj⟩ := centered_price hg.bounds.lower_pos hg.bounds.upper_pos hg.bounds.decay
    hg.logControl.nonneg hγ hb (tailLevel_pos hg.bounds.upper_pos hg.bounds.decay).le
  refine hu.complete hf hb.folded hγ
    (M := comparisonConstant c C₀ a A a₀ L₁ c₁ A₁) ?_
  have hh := regime_eventually b₀ hP.le hg.logControl.nonneg hg.bounds.upper_pos
    hg.bounds.decay hL hB hB₁ hr hr' hr''
  filter_upwards [he,hh] with n hq hw
  obtain ⟨Q,hq,hg'⟩ := hq
  intro hn t ht
  rw [hf.datum.solution_independent hg.datum hn hb.folded hγ.nonpos t]
  have hv := in_time ht
  exact hq.product_entropy hn hγ hb.folded hg hr hB hP.le hj hw (in_window ht)
    (hu.density t hv) hu.amplitude hu.exponent (hu.lower t hv) (hg' t ht)

end Tilt

end Matching

end FengWangKac.Boltzmann
