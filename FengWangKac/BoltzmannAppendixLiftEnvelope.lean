import FengWangKac.BoltzmannAppendixLiftBounds

/-! # A Gaussian envelope for the recoil amplification and the fourth power of the span -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def amplification (s : ℝ) (w : Velocity) := exp (s/2 * bracket w^2)

def liftBudget (B R : ℝ) := 1000 * B * R^4

def recoilPrice (C s N : ℝ) :=
  1000 * (2*N)^4 * (C * exp (s/2) * polynomialPrice (s/2) 8)

theorem recoilPrice_nonneg (hw : Weight f c C s A) (N : ℝ) : 0 ≤ recoilPrice C s N :=
  mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hw.bounds.upper_pos.le (exp_pos _).le)
    (polynomialPrice_pos (half_pos hw.bounds.decay) _).le)

theorem span_product (v : Velocity) (x : Spin) :
    spanSize v x ≤ 2 * bracket v * bracket (partner v x) := by
  have hv := bracket_ge_one v
  have hw := bracket_ge_one (partner v x)
  unfold spanSize
  linarith only [le_mul_of_one_le_right (bracket_pos v).le hw,
    le_mul_of_one_le_left (bracket_pos (partner v x)).le hv]

theorem amplified_density (hw : Weight f c C s A) (w : Velocity) :
    f w * amplification s w * bracket w^4 ≤
      C * exp (s/2) * polynomialPrice (s/2) 8 * tail 4 w := by
  have hp : 0 < C * exp (s/2) := mul_pos hw.bounds.upper_pos (exp_pos _)
  have he : f w * amplification s w ≤ C * exp (s/2) * exp (-(s/2)*‖w‖^2) := by
    refine (mul_le_mul_of_nonneg_right (hw.bounds.upper w) (exp_pos _).le).trans_eq ?_
    rw [bell,mul_assoc,mul_assoc,← exp_add,← exp_add,bracket_sq]
    congr 2
    ring
  have hh := he.trans (mul_le_mul_of_nonneg_left
    (polynomial_bound (half_pos hw.bounds.decay) 8 w) hp.le)
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ bracket w^4)).trans_eq ?_
  rw [← mul_assoc (C * _),mul_assoc (C * _ * _)]
  exact congrArg (_ * ·) (tail_cancel 4 4 w)

theorem recoil_price (hw : Weight f c C s A) (hN : 0 ≤ N) (v : Velocity) (x : Spin) :
    f (partner v x) * liftBudget (amplification s (partner v x)) (N * spanSize v x) ≤
      recoilPrice C s N * envelope v x := by
  have hs := mul_le_mul_of_nonneg_left (span_product v x) hN
  have ha := pow_le_pow_left₀ (mul_nonneg hN (span_pos v x).le) hs 4
  have hb : 0 < amplification s (partner v x) := exp_pos _
  have ht := mul_le_mul_of_nonneg_left ha (mul_nonneg (hw.pos (partner v x)).le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000) hb.le))
  have he := mul_le_mul_of_nonneg_left (amplified_density hw (partner v x))
    (by positivity : 0 ≤ 1000 * (2*N)^4 * bracket v^4)
  unfold liftBudget recoilPrice envelope
  linarith only [ht,he]

theorem recoil_angle (hs : 0 < s) (N : ℝ) :
    ∃ ζ ∈ Ioc (0:ℝ) 1, ∀ v : Velocity, ∀ x : Spin, ∀ θ ∈ Icc 0 (aperture ζ v),
      2 * (N * spanSize v x)^2 * θ ≤ s/2 * bracket (partner v x)^2 := by
  obtain ⟨ζ,hz,hc⟩ := small_parameter (half_pos hs) (by positivity : 0 ≤ 8*N^2)
  refine ⟨ζ,hz,fun v x θ ht => ?_⟩
  have hh := (aperture_iff _ _ _).mp ht.2
  have hh' := pow_le_pow_left₀ (span_pos v x).le (span_product v x) 2
  have ha := mul_le_mul_of_nonneg_left hh' (mul_nonneg (sq_nonneg N) ht.1)
  have hb := mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg N) (sq_nonneg (bracket (partner v x))))
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hc (sq_nonneg (bracket (partner v x)))]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
