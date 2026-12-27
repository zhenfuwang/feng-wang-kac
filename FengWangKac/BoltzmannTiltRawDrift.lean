import FengWangKac.BoltzmannTiltTrialConstruction

/-! # The marginal of the exact pair update is a forward collision step -/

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

theorem update_row (hw : Clock W B) (hf : PositiveDensity f) (ht : Test f) :
    ∀ᵐ x ∂volume, rowDensity f (updated W B f) x =
      f x + B⁻¹ * Boltzmann.Q W f f x := by
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hj := (hw.bounded.generator hi).const_mul B⁻¹
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with x hx hy
  rw [rowDensity,partner_eq hf,update_density hw hf ht,integral_add hx hy,
    integral_const_mul,Boltzmann.Q]
  simp only [product,integral_const_mul,hf.mass,mul_one]

theorem update_row_int (hw : Clock W B) (hf : PositiveDensity f) (ht : Test f) :
    Integrable (rowDensity f (updated W B f)) ∧
      (∫ x, rowDensity f (updated W B f) x) = 1 := by
  have hi := (update_mass hw hf ht).1
  refine ⟨row_integrable hf hi,?_⟩
  refine Eq.trans ?_ (Eq.trans (integral_prod _ hi).symm (update_mass hw hf ht).2)
  simp_rw [rowDensity,partner_eq hf]

theorem update_row_gap (hw : Clock W B) (hf : PositiveDensity f) (ht : Test f) :
    (∫ x, |rowDensity f (updated W B f) x - f x|) ≤ 2 := by
  obtain ⟨hi,hu⟩ := update_row_int hw hf ht
  have hj := hf.integrable
  refine (integral_mono (hi.sub' hj).abs (hi.add'' hj) (fun x => ?_)).trans_eq ?_
  · have hx : 0 ≤ rowDensity f (updated W B f) x := by
      rw [rowDensity,partner_eq hf]
      exact integral_nonneg (fun y => mul_nonneg
        ((by norm_num : (0:ℝ) ≤ 1/2).trans (updated_lower hw hf _)) (product_pos hf _).le)
    exact abs_le.mpr ⟨by linarith only [hx],by linarith only [hf.pos x]⟩
  rw [integral_add hi hj,hu,hf.mass]
  norm_num

theorem raw_drift (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) :
    ∀ᵐ x ∂volume, rateClock b₀ * (rowDensity f (rawPair b₀ γ f) x - f x) =
      Boltzmann.Q (retained b₀ γ) f f x := by
  have hw := retained_clock hb hγ
  filter_upwards [update_row hw hf.density (slice_test hf)] with x hx
  rw [rawPair,hx,add_sub_cancel_left,mul_inv_cancel_left₀ hw.positive.ne']

end Tilt

end Matching

end FengWangKac.Boltzmann
