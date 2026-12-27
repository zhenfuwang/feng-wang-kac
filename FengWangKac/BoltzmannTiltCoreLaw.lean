import FengWangKac.BoltzmannTiltBlurComparison

/-! # Mass of a bounded likelihood and the density of its first marginal -/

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

theorem pairDensity_integrable (hf : PositiveDensity f) (ht : Test P) :
    Integrable (pairDensity f P) := by
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  simpa only [pairDensity,mul_comm] using weighted_test hi ht

theorem partner_eq (hf : PositiveDensity f) (P : Pair → ℝ) (x : Velocity) :
    partner f P x * f x = ∫ y, pairDensity f P (x,y) := by
  rw [partner,velocityLaw_integral hf,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [pairDensity,product]
  ring

theorem partner_mass (hf : PositiveDensity f) (ht : Test P) :
    (∫ x, partner f P x ∂velocityLaw f) = ∫ p, pairDensity f P p := by
  refine Eq.trans ?_ (integral_prod _ (pairDensity_integrable hf ht)).symm
  rw [velocityLaw_integral hf]
  simp_rw [partner_eq hf]

theorem normalize_spatial (h : Spatial P K) (hc : 0 ≤ C) :
    Spatial (fun p => C*P p) K := by
  refine ⟨h.slope,(Test.const _).mul h.test,fun _ => mul_nonneg hc (h.nonneg _),
    fun p => congrArg (C*·) (h.symm p),fun p q => ?_⟩
  rw [mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (h.compare p q) hc

def normalizer (f : Velocity → ℝ) (P : Pair → ℝ) := ∫ p, pairDensity f P p

def normalized (f : Velocity → ℝ) (P : Pair → ℝ) (p : Pair) := (normalizer f P)⁻¹ * P p

theorem normalized_law (hf : PositiveDensity f) (hm : Measurable f) (h : Spatial P K)
    (hp : 0 < normalizer f P) : Law f (normalized f P) := by
  have hu : Spatial (normalized f P) K := normalize_spatial h (inv_nonneg.mpr hp.le)
  refine ⟨hf,hm,hu.test,hu.nonneg,hu.symm,?_⟩
  rw [partner_mass hf hu.test]
  have he (p : Pair) : pairDensity f (normalized f P) p =
      (normalizer f P)⁻¹ * pairDensity f P p := mul_assoc _ _ _
  simp_rw [he,integral_const_mul]
  exact inv_mul_cancel₀ hp.ne'

theorem normalizer_lower (hf : PositiveDensity f) (ht : Test P) (hp : ∀ p, 1/2 ≤ P p) :
    1/2 ≤ normalizer f P := by
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  refine le_trans (le_of_eq ?_) (integral_mono (hi.const_mul (1/2)) (pairDensity_integrable hf ht)
    (fun p => mul_le_mul_of_nonneg_right (hp p) (product_pos hf p).le))
  rw [integral_const_mul,product_mass hf,mul_one]

end Tilt

end Matching

end FengWangKac.Boltzmann
