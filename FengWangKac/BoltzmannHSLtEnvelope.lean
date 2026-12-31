import FengWangKac.BoltzmannHSLtRead

/-! # Uniform marginal entropy from a Gaussian product envelope -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Comparison

theorem profile_bound (hC : 0 < C) (ha : 0 < a) (hx : ParticleLaw f C a X₁)
    (hn : 2 ≤ n) :
    let g := thermal (1/(2*a)) 0
    EntropyPair X₁ (tensorDensity g) ∧
      normalizedEntropy X₁ (tensorDensity g) ≤ |log (C / thermalScale (1/(2*a)))| := by
  intro g
  have hp : 0 < 1/(2*a) := by positivity
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hp 0
  have he : EntropyPair X₁ (tensorDensity g) :=
    hx.entropy_reference hC ha hg.density hg.bounds
  have ht : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let k := thermalScale (1/(2*a))
  have hk : 0 < k := thermalScale_pos hp
  have hw : g = bell k a := by
    ext v
    simp only [g,thermal,sub_zero,k]
    rw [show 1 / (2 * (1 / (2 * a))) = a by field_simp]
  have hh (V : Configuration n) :
      profile C a V / tensorDensity g V = (C / k)^n := by
    rw [hw,← profile,profile_eq,profile_eq,div_pow,mul_div_mul_right _ _ (exp_pos _).ne']
  have hi := hx.integrable.mul_const ((n:ℝ) * log (C/k))
  have hu : (∫ V, entropyDensity X₁ (tensorDensity g) V) ≤ ∫ V, X₁ V * (n * log (C/k)) := by
    refine integral_mono_ae he.integrable hi ?_
    filter_upwards [hx.bounds,he.pos] with V hV hw'
    unfold entropyDensity
    rcases hV.1.eq_or_lt with h|h
    · simp [← h]
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hu := log_le_log (div_pos h hw') (div_le_div_of_nonneg_right hV.2 hw'.le)
    rwa [hh,log_pow] at hu
  rw [integral_mul_const,hx.mass,one_mul] at hu
  refine ⟨he,(mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr ht.le)).trans ?_⟩
  rw [inv_mul_cancel_left₀ ht.ne']
  exact le_abs_self _

end Comparison

end Continuation.PairLimit
end FengWangKac.Boltzmann
