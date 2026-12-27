import FengWangKac.BoltzmannTiltUniformMixture

/-! # A uniform cubic logarithmic estimate under explicit one-particle approximation hypotheses -/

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

def comparisonConstant (c C a A a₀ L₁ c₁ A₁ : ℝ) :=
  switchConstant c₁ C a A₁ 1 (mixtureConstant c C a A a₀ L₁)

theorem transfer_scale (hn : Large n) :
    scalePow n 15 * ((scalePow n (-770))^2 + scalePow n (-979)) ≤ 1*(n:ℝ)⁻¹ := by
  rw [one_mul]
  exact ((power_self n 15).mul ((power_self n (-770)).square.sum
    (power_self n (-979)) hn)).at_most_inv hn (by norm_num)

theorem Trial.product_entropy (h : Trial n b₀ γ f Q a₀ C₀ a L B L₁ B₁)
    (hn : 2 ≤ n) (hγ : VerySoft γ) (hb : b₀.Folded) (hf : LogSlice f c C₀ a A L₀)
    (hr : 0 < a₀) (hB : 0 ≤ B) (hP : 0 ≤ B₀)
    (hj : CenteredPrice b₀ γ c C₀ a L₀ (tailLevel C₀ a) B₀)
    (hu : Regime n b₀ B₀ L₀ C₀ a (logRadius a₀ n) L B B₁)
    (ht : t ∈ Icc (0:ℝ) ((n:ℝ)^((-5:ℝ)/6)))
    (hg : PositiveDensity g) (hc : 0 < c₁) (hA : 0 < A₁)
    (hl : ∀ᵐ v ∂volume, bell c₁ A₁ v ≤ g v)
    (he : ReferenceError (mixture f Q (speed n L*t)) g (scalePow n (-770)) (scalePow n (-979))) :
    let Y := hf.datum.solution hn hb hγ.nonpos t
    EntropyPair Y (tensorDensity g) ∧ normalizedEntropy Y (tensorDensity g) ≤
      comparisonConstant c C₀ a A a₀ L₁ c₁ A₁ * shortFactor n := by
  have hy := h.mixture_entropy hn hγ hb hf hr hB hP hj hu ht
  have hw := hu.clock_window (hu.large.power_time ht)
  have hv := Set.right_mem_Icc.mpr ht.1
  have ha := h.law.upper_mixture hf.bounds (hw.mem hv) h.gaussian
  have hz : GaussianComparison (mixture f Q (speed n L*t)) g c₁ C₀ a A₁ :=
    ⟨h.law.mixture_density (hw.lt hv),hg,hc,ha.upper_pos,ha.decay,hA,
      ae_of_all _ ha.upper,hl⟩
  exact switch_reference hz he hn (scalePow_one hu.large.one (by norm_num : (0:ℝ) ≤ 15))
    (scalePow_ratio hu.large.one) zero_le_one (transfer_scale hu.large) hy.1 hy.2

end Tilt

end Matching

end FengWangKac.Boltzmann
