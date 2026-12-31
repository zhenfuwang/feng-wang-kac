import FengWangKac.BoltzmannPowerWeightSobolev

/-! # Sobolev control of the full family of weighted cubic integrals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)

theorem root_energy (hf : LogSlice f c C a A L) :
    Expected volume (energyDensity (root j₀ f))
      (info (2*j₀+1) f / 2 + (8*degree j₀^2) * Relaxation.moment (2*(2*j₀+1+1)) f) := by
  have h₁ : Expected volume (fun v => weight (2*j₀+1) v * energyDensity (amplitude f) v)
      (info (2*j₀+1) f / 4) :=
    ⟨weighted_energy_int _ hf,le_of_eq (by unfold info; ring)⟩
  have h₂ : Expected volume (Relaxation.weight (2*(2*j₀+1+1)) f)
      (Relaxation.moment (2*(2*j₀+1+1)) f) :=
    ⟨Relaxation.weight_int hf (by omega),le_rfl⟩
  have hi := (h₁.scale zero_le_two).add (h₂.scale (by positivity : (0:ℝ) ≤ 8*degree j₀^2))
  refine (hi.mono ?_ (fun v => sq_nonneg _) (root_bound j₀ hf)).trans (le_of_eq (by ring))
  exact (((root_c1 j₀ hf).continuous_fderiv le_rfl).norm.pow 2).measurable

theorem cubic (hf : LogSlice f c C a A L) :
    Expected volume (fun v => weight (2*j₀+1) v^3 * f v^3)
      (sobolevFactor^6 * (info (2*j₀+1) f / 2 +
        (8*degree j₀^2) * Relaxation.moment (2*(2*j₀+1+1)) f)^3) := by
  have hg := root_c1 j₀ hf
  have he := root_energy j₀ hf
  have hi : Integrable (fun v => ‖root j₀ f v‖^2) := by
    simp_rw [root_square j₀ hf.density,weight_bracket]
    exact moment_int hf.density hf.bounds (by omega)
  have hj : Integrable (fun v => ‖root j₀ f v‖^6) := by
    simp_rw [root_sixth j₀ hf.density]
    exact cube_int _ hf
  have hq := sixth_limit hg hj
  simp_rw [root_sixth j₀ hf.density] at hq
  have hm := ((LongTime.energy_limit hg hi he.integrable).pow 3).const_mul (sobolevFactor^6)
  refine ⟨cube_int _ hf,(le_of_tendsto_of_tendsto hq hm
    (Eventually.of_forall fun j => compact_sobolev (truncated_c1 hg j)
      (truncated_compact _ _))).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg fun _ => sq_nonneg _) he.le 3) (by positivity)

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
