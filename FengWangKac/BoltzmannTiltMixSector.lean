import FengWangKac.BoltzmannTiltInitialBudget

/-! # Comparison with the product of the clock marginals on the energy sector -/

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

namespace Law
variable (h : Law f Q)
include h

theorem mixture_bounds (hg : TwoGaussians f c C a A) (ht : τ ∈ Icc (0:ℝ) (1/2)) :
    ∃ C', TwoGaussians (mixture f Q τ) (c/2) C' a A := by
  have hu : τ ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt (by norm_num)⟩
  obtain ⟨B,hB⟩ := (h.relative_test τ).bound
  have hb (x) : relative f Q τ x ≤ B := (le_abs_self _).trans (hB x)
  have hp := (h.relative_pos hu 0).trans_le (hb 0)
  refine ⟨B*C,half_pos hg.lower_pos,mul_pos hp hg.upper_pos,hg.decay,hg.exponent,?_,?_⟩
  · intro v
    have hr : 1/2 ≤ relative f Q τ v :=
      le_trans (by linarith only [ht.2]) (h.relative_lower ht.1 v)
    have hl := (mul_le_mul_of_nonneg_left (hg.lower v) (by norm_num : (0:ℝ) ≤ 1/2)).trans
      (mul_le_mul_of_nonneg_right hr (h.density.pos v).le)
    unfold mixture
    refine le_trans ?_ hl
    unfold bell
    exact le_of_eq (by ring)
  intro v
  unfold mixture
  refine (mul_le_mul (hb v) (hg.upper v) (h.density.pos v).le hp.le).trans_eq ?_
  rw [bell,bell,mul_assoc]

theorem sector_mixture (hg : TwoGaussians f c C a A) (ht : τ ∈ Icc (0:ℝ) (1/2))
    (hc : Controlled Q R L B) (hb : 8*τ*B ≤ 1) (hn : 2 ≤ n) (hl : Dimer.level n ≤ R^2)
    (hs : Sector S R₀) (hx : SectorLaw S x₀)
    (hi : Integrable (entropyDensity x₀ (Tilt.density f Q τ))) :
    let G := tensorDensity (N := n) (mixture f Q τ)
    EntropyPair x₀ G ∧ normalizedEntropy x₀ G ≤
      2 * normalizedEntropy x₀ (Tilt.density f Q τ) + (n:ℝ)⁻¹ * (Dimer.momentCost (2*L) * R^6) := by
  have hu : τ ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt (by norm_num)⟩
  obtain ⟨_,hB⟩ := h.mixture_bounds hg ht
  have hF := hx.entropy hs (h.mixture_density hu) hB
  refine ⟨hF,?_⟩
  have he := h.entropy_mixture hu hc ht.2 hb (by omega) hl hF hi
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq (by
    unfold normalizedEntropy
    ring)

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
