import FengWangKac.BoltzmannTiltProfileGap
import FengWangKac.BoltzmannNearCollision

/-! # Comparing gain ratios at coupled scattering directions -/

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

theorem speed_gap (v w z : Velocity) :
    |Boltzmann.speed (v,w) - Boltzmann.speed (v,z)| ≤ ‖z-w‖ := by
  refine (abs_norm_sub_norm_le (v-w) (v-z)).trans ?_
  rw [show v-w-(v-z) = z-w by abel]

theorem gain_near (hf : LogSlice f c C a A L) (hR : 1 ≤ R)
    (hp : pairSize (x,y) ≤ R^2) (hq : pairSize (x,z) ≤ R^2)
    (h₁ : ‖(outgoing (x,z) ω).1 - (outgoing (x,y) σ).1‖ ≤ 5*‖z-y‖)
    (h₂ : ‖(outgoing (x,z) ω).2 - (outgoing (x,y) σ).2‖ ≤ 5*‖z-y‖) :
    gainRatio f ((x,y),σ) ≤ exp (11*L*R*‖z-y‖) * gainRatio f ((x,z),ω) := by
  have hl := hf.logControl.nonneg
  have hr := zero_le_one.trans hR
  have hi {v w : Velocity} (hv : linearEnergy v ≤ R^2) (hw : linearEnergy w ≤ R^2) :
      |log (f v) - log (f w)| ≤ L*R*‖v-w‖ := by
    have he := hf.logControl.increment (one_le_pow₀ hR (n := 2))
      (show v ∈ energyBall (R^2) from hv) (show w ∈ energyBall (R^2) from hw)
    rw [Real.sqrt_sq hr] at he
    exact he
  have hp' : pairSize (outgoing (x,y) σ) ≤ R^2 := by rwa [pairSize_outgoing]
  have hq' : pairSize (outgoing (x,z) ω) ≤ R^2 := by rwa [pairSize_outgoing]
  have ha := hi ((pairSize_left _).trans hq') ((pairSize_left _).trans hp')
  have hb := hi ((pairSize_right _).trans hq') ((pairSize_right _).trans hp')
  have hc := hi ((pairSize_right _).trans hq) ((pairSize_right _).trans hp)
  have hh (p : Pair) (u : Direction) : 0 < gainRatio f (p,u) :=
    div_pos (product_pos hf.density _) (product_pos hf.density _)
  apply (Real.log_le_log_iff (hh _ _) (mul_pos (exp_pos _) (hh _ _))).mp
  rw [Real.log_mul (exp_pos _).ne' (hh _ _).ne',Real.log_exp]
  rw [gainRatio,gainRatio,log_div (product_pos hf.density _).ne' (product_pos hf.density _).ne',
    log_div (product_pos hf.density _).ne' (product_pos hf.density _).ne']
  simp only [after,before,product,log_mul (hf.density.pos _).ne' (hf.density.pos _).ne']
  have hj := mul_nonneg hl hr
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).1,(abs_le.mp hc).2,
    mul_le_mul_of_nonneg_left h₁ hj,mul_le_mul_of_nonneg_left h₂ hj]

theorem gain_tiny (hf : LogSlice f c C a A L) (hR : 1 ≤ R)
    (hp : pairSize p₀ ≤ R^2) (hs : 32*R*Boltzmann.speed p₀ ≤ 1) (σ : Direction) :
    gainRatio f (p₀,σ) ≤ exp (2*L) := by
  have hl := hf.logControl.nonneg
  have hr := zero_le_one.trans hR
  have ht := (sqrt_le_sqrt hp).trans_eq (sqrt_sq hr)
  have hh := mul_le_mul ht (shift_le_speed p₀ σ) (norm_nonneg _) hr
  have hv : √(pairSize p₀)*‖shift p₀ σ‖ ≤ 1 := by linarith only [hh,hs]
  have hu := (le_abs_self _).trans (hf.log_shift p₀ σ)
  rw [mul_assoc (2*L)] at hu
  have hi : 0 < gainRatio f (p₀,σ) := div_pos (product_pos hf.density _) (product_pos hf.density _)
  exact (log_le_iff_le_exp hi).mp (hu.trans (mul_le_of_le_one_right (by positivity) hv))

end Tilt

end Matching

end FengWangKac.Boltzmann
