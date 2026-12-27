import FengWangKac.BoltzmannJumpComparison
import FengWangKac.BoltzmannTiltGrowth
import FengWangKac.BoltzmannUniformProbability
import FengWangKac.BoltzmannPairEntropy

/-! # Lifting the uniformized pair update to the full particle reference -/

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

def updated (W : Rate) (L : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  Uniformization.step W L (product f f) p / product f f p

theorem product_test (hf : Test f) : Test (product f f) :=
  (hf.comp measurable_fst).mul (hf.comp measurable_snd)

theorem updated_meas (W : Rate) (L : ℝ) (hf : Test f) : Measurable (updated W L f) :=
  (step_meas _ _ (product_test hf).meas).div (product_test hf).meas

theorem updated_lower (hw : Clock W L) (hf : PositiveDensity f) (p : Pair) :
    1/2 ≤ updated W L f p := by
  have hp := product_pos hf p
  have hL := hw.positive
  have hg : 0 ≤ gain W (product f f) p :=
    integral_nonneg fun σ => mul_nonneg (W.nonneg _) (product_pos hf _).le
  rw [updated,le_div_iff₀ hp,Uniformization.step,le_inv_mul_iff₀ hL]
  linarith only [hg,mul_le_mul_of_nonneg_right (hw.hold_lower p) hp.le]

theorem updated_gain (hw : Clock W L) (hf : PositiveDensity f) (p : Pair) :
    (∫ σ, W (p,σ) * gainRatio f (p,σ) ∂surface) =
      L * updated W L f p - (L - W.pair.frequency p) := by
  have he (σ : Direction) : W (p,σ) * gainRatio f (p,σ) =
      W (p,σ) * product f f (outgoing p σ) / product f f p := (mul_div_assoc _ _ _).symm
  simp_rw [he,integral_div]
  change gain W (product f f) p / product f f p = _
  rw [updated,Uniformization.step,hold]
  have hp := product_pos hf p
  have hL := hw.positive
  field_simp
  ring

theorem gain_finite (hw : Clock W L) (ht : Test f) (p : Pair) :
    Integrable (fun σ => W (p,σ) * gainRatio f (p,σ)) surface := by
  obtain ⟨B,hB⟩ := (product_test ht).bound
  have hi := hw.gain_integrable (product_test ht).meas (B := B)
    (by simpa only [Real.norm_eq_abs] using hB) p
  have he (σ : Direction) : W (p,σ) * gainRatio f (p,σ) =
      W (p,σ) * product f f (outgoing p σ) / product f f p := (mul_div_assoc _ _ _).symm
  simp_rw [he]
  exact hi.div_const _

theorem particle_update (hw : Clock W L) (hf : PositiveDensity f) (ht : Test f) (hij : i ≠ j) :
    (W.particle hij).Update L (tensorDensity f) (fun X => updated W L f (extract i j X)) := by
  refine ⟨Rate.bounded_particle hij hw.bounded,tensorDensity_pos hf.pos,?_,?_,?_⟩
  · have hm := ht.meas
    unfold tensorDensity
    fun_prop
  · intro X
    simp_rw [Rate.particle_target,tensor_ratio hf hij]
    exact gain_finite hw ht (extract i j X)
  intro X
  simp_rw [Jump.gainRatioIntegral,Rate.particle_target,tensor_ratio hf hij]
  exact updated_gain hw hf (extract i j X)

end Tilt

end Matching

end FengWangKac.Boltzmann
