import FengWangKac.BoltzmannTiltUpdateVariation

/-! # Mass, symmetry and a Gaussian bound for the updated product -/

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

theorem slice_test (hf : LogSlice f c C a A L) : Test f := by
  refine ⟨hf.continuous.measurable,C,fun x => ?_⟩
  rw [abs_of_pos (hf.density.pos _)]
  refine (hf.bounds.upper _).trans (mul_le_of_le_one_right hf.bounds.upper_pos.le ?_)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf.bounds.decay.le)
    (sq_nonneg _))

theorem update_excess (hw : Clock W L) (hf : PositiveDensity f) (ht : Test f) (p : Pair) :
    updated W L f p = 1 + L⁻¹*excess W f p := by
  unfold excess
  simp_rw [mul_sub,mul_one]
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.bounded.integrable p
  rw [integral_sub (gain_finite hw ht p) hi,updated_gain hw hf]
  change _ = 1+L⁻¹*(L*updated W L f p-(L-W.pair.frequency p)-W.pair.frequency p)
  have hl := hw.positive
  field_simp
  ring

theorem update_symm (hw : Clock W L) (hf : PositiveDensity f) (ht : Test f) (p : Pair) :
    updated W L f p.swap = updated W L f p := by
  rw [update_excess hw hf ht,excess_swap,← update_excess hw hf ht]

def pairDensity (f : Velocity → ℝ) (Q : Pair → ℝ) (p : Pair) := Q p * product f f p

theorem update_density (hw : Clock W L) (hf : PositiveDensity f) (ht : Test f) :
    pairDensity f (updated W L f) = fun p => product f f p +
      L⁻¹*W.pair.generator (product f f) p := by
  funext p
  rw [pairDensity,update_excess hw hf ht,add_mul,one_mul,mul_assoc,excess_product hf]

theorem product_mass (hf : PositiveDensity f) : (∫ p, product f f p) = 1 := by
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  refine (integral_prod _ hi).trans ?_
  simp only [product,integral_const_mul,hf.mass,mul_one]

theorem update_mass (hw : Clock W L) (hf : PositiveDensity f) (ht : Test f) :
    Integrable (pairDensity f (updated W L f)) ∧ (∫ p, pairDensity f (updated W L f) p) = 1 := by
  rw [update_density hw hf ht]
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hj := (hw.bounded.generator hi).const_mul L⁻¹
  refine ⟨hi.add'' hj,?_⟩
  rw [integral_add hi hj,integral_const_mul,hw.bounded.mass hi,product_mass hf,mul_zero,add_zero]

theorem update_gaussian (hw : Clock W B) (hf : LogSlice f c C a A L) (p : Pair) :
    pairDensity f (updated W B f) p ≤ 2*C^2 * pairBell a p := by
  rw [pairDensity,updated,div_mul_cancel₀ _ (product_pos hf.density p).ne',
    Uniformization.step,inv_mul_le_iff₀ hw.positive]
  have h₁ := mul_le_mul (hold_upper W B p) (hf.bounds.pair_upper p)
    (product_pos hf.density _).le hw.positive.le
  have h₂ : gain W (product f f) p ≤ B * (C^2 * pairBell a p) := hf.bounds.gain hw.bounded p
  linarith only [h₁,h₂]

end Tilt

end Matching

end FengWangKac.Boltzmann
