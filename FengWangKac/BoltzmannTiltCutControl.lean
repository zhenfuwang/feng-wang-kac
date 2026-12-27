import FengWangKac.BoltzmannTiltRenyiTransfer
import FengWangKac.BoltzmannBoundedSector

/-! # Reference comparison for the unconditioned flow and the cutoff assumptions -/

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

def CutControl (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (Q : Pair → ℝ)
    (L R B ε K : ℝ) : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ W W' : Rate, ∃ D : ℝ,
    Combination (cutoff b γ ρ) W W' 1 1 ∧
    Approx W L f Q (tailError R B ε) K ∧ SoftPart b γ W' D ∧ SmallChanges W'

theorem enlarge (hf : LogSlice f c C a A L) (hc : C ≤ C₀) : LogSlice f c C₀ a A L := by
  refine ⟨hf.density,⟨hf.bounds.lower_pos,hf.bounds.upper_pos.trans_le hc,
    hf.bounds.decay,hf.bounds.exponent,hf.bounds.lower,?_⟩,hf.logControl⟩
  exact fun v => (hf.bounds.upper v).trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)

theorem Law.upper_mixture (h : Law f Q) (hf : TwoGaussians f c C a A)
    (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hg : ∀ v, partner f Q v * f v ≤ bell C a v) :
    TwoGaussians (mixture f Q τ) (c/2) C a A := by
  obtain ⟨_,hl⟩ := h.mixture_bounds hf hτ
  refine ⟨hl.lower_pos,hf.upper_pos,hf.decay,hf.exponent,hl.lower,?_⟩
  intro v
  unfold mixture relative
  linarith only [mul_le_mul_of_nonneg_left (hf.upper v) (by linarith only [hτ.2] : 0 ≤ 1-τ),
    mul_le_mul_of_nonneg_left (hg v) hτ.1]

theorem bounded_mixture (hf : GaussianDatum f C a) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (ht : 0 ≤ t) (hg : PositiveDensity g)
    (h : TwoGaussians g c C a A)
    (hr : EntropyPair ((particleForm hn hw).flow t (hf.low n)) (tensorDensity g))
    (hm : normalizedEntropy ((particleForm hn hw).flow t (hf.low n)) (tensorDensity g) ≤ M) :
    EntropyPair (hf.boundedFlow hn hw t) (tensorDensity g) ∧
      normalizedEntropy (hf.boundedFlow hn hw t) (tensorDensity g) ≤
        M + Boltzmann.tailError c C a A * (n:ℝ)⁻¹ := by
  have he := hf.bounded_comparison hn hw ht hg h hr
  exact ⟨he.1,he.2.trans (add_le_add hm (mul_le_mul_of_nonneg_left
    (tail_exp_inv (show 0 < n by omega)) h.tailError_pos.le))⟩

end Tilt

end Matching

end FengWangKac.Boltzmann
