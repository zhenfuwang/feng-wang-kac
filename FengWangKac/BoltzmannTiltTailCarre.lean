import FengWangKac.BoltzmannTiltThermalFlux

/-! # High energy collision drift from the sector radius and a quadratic tail -/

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

def highCost (b : Angular) (L R₀ : ℝ) := 9*L^2*b.betaTwo * √(1+2*R₀^2)

theorem highCost_nonneg (b : Angular) (L R₀ : ℝ) : 0 ≤ highCost b L R₀ :=
  mul_nonneg (mul_nonneg (by positivity) b.second_pos.le) (sqrt_nonneg _)

theorem weight_sector (hγ : VerySoft γ) (hv : ‖p₀.1‖ ≤ R₀) (hw : ‖p₀.2‖ ≤ R₀) :
    pairWeight γ p₀ ≤ √(1+2*R₀^2) * pairSize p₀ := by
  have hu : pairSize p₀ ≤ 1+2*R₀^2 := by
    unfold pairSize energy
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,pow_le_pow_left₀ (norm_nonneg _) hw 2]
  have ho : softOrder γ ≤ 1/2 := by unfold softOrder; linarith only [hγ.1]
  rw [pairWeight,rpow_add (pairSize_pos p₀),rpow_one,mul_comm (pairSize p₀)]
  refine mul_le_mul_of_nonneg_right ?_ (pairSize_pos p₀).le
  refine (rpow_le_rpow_of_exponent_le (pairSize_one p₀) ho).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact sqrt_le_sqrt hu

theorem high_step (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : b₀.Folded)
    (hw : ∀ z, W z ≤ full b₀ γ z) (ha : AboveEnergy W (2+R^2)) (hij : i ≠ j)
    (hv : ‖X i‖ ≤ R₀) (hw' : ‖X j‖ ≤ R₀) :
    carreStep W i j (sampleSum (initialLog f)) X ≤
      highCost b₀ L R₀ * pairTail R (extract i j X) := by
  let p := extract i j X
  rw [carre_step_sum W hij]
  simp only [initialLog_delta hf.density]
  by_cases he : R^2 < energy p
  · rw [pairTail,if_pos he]
    have hv' := weight_sector (p₀ := p) hγ hv hw'
    refine (hf.log_square_radial hγ hb hw p).trans ?_
    rw [highCost,mul_assoc (9*L^2*b₀.betaTwo)]
    exact mul_le_mul_of_nonneg_left hv' (mul_nonneg (by positivity) b₀.second_pos.le)
  have hz (σ) : W (extract i j X,σ) = 0 := by
    by_contra hn
    have hm : 2+R^2 ≤ pairSize p := ha (p,σ) hn
    rw [pairSize] at hm
    linarith
  simp only [hz,zero_mul,integral_zero]
  exact mul_nonneg (highCost_nonneg _ _ _) (pairTail_nonneg _ _)

theorem high_carre (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (hb : b₀.Folded)
    (hw : ∀ z, W z ≤ full b₀ γ z) (ha : AboveEnergy W (2+R^2))
    (hn : 2 ≤ n) (hS : Sector S R₀) (hv : X ∈ S) :
    carreMean W (sampleSum (initialLog f)) X ≤
      ((n:ℝ)⁻¹ * highCost b₀ L R₀) * pairAverage (pairTail R) X := by
  have he := pairs_mono (A := fun i j => carreStep W i j (sampleSum (initialLog f)) X)
    (B := fun i j => highCost b₀ L R₀ * pairTail R (extract i j X))
    (fun i j hij => high_step hf hγ hb hw ha hij.ne (hS.bounded X hv i) (hS.bounded X hv j))
  refine (mul_le_mul_of_nonneg_left he (normalization_pos hn).le).trans_eq ?_
  rw [← pairs_mul,normalization,pairAverage]
  ring

end Tilt

end Matching

end FengWangKac.Boltzmann
