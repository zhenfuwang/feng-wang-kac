import FengWangKac.BoltzmannTiltRawDrift

/-! # The retained forward step as a positive marginal mixture -/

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

def forward (W : Rate) (f : Velocity → ℝ) (t : ℝ) (x : Velocity) :=
  f x + t * Boltzmann.Q W f f x

theorem forward_integrable (hw : Clock W B) (hf : PositiveDensity f) (t : ℝ) :
    Integrable (forward W f t) :=
  hf.integrable.add'' ((Q_integrable hw.bounded hf.integrable hf.integrable).const_mul t)

theorem forward_eq (hw : Clock W B) (hf : PositiveDensity f) (ht : Test f) (t : ℝ) :
    ∀ᵐ x ∂volume, forward W f t x =
      f x + B*t*(rowDensity f (updated W B f) x - f x) := by
  filter_upwards [update_row hw hf ht] with x hx
  rw [forward,hx,add_sub_cancel_left]
  have hp := hw.positive
  field_simp

theorem forward_lower (hw : Clock W B) (hf : PositiveDensity f) (hf' : Test f)
    (ht : 0 ≤ t) (hl : B*t ≤ 1/2) :
    ∀ᵐ x ∂volume, f x ≤ 2*forward W f t x := by
  filter_upwards [forward_eq hw hf hf' t] with x hx
  have hu : 0 ≤ rowDensity f (updated W B f) x := by
    rw [rowDensity,partner_eq hf]
    exact integral_nonneg (fun y => mul_nonneg
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (updated_lower hw hf _)) (product_pos hf _).le)
  linarith only [hx,mul_le_mul_of_nonneg_right hl (hf.pos x).le,
    mul_nonneg (mul_nonneg hw.positive.le ht) hu]

theorem mixture_eq (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ) (x : Velocity) :
    mixture f Q τ x = f x + τ*(rowDensity f Q x - f x) := by
  unfold mixture relative rowDensity
  ring

theorem clock_speed_gap (hn : 2 ≤ n) (hb : 0 ≤ B) :
    B ≤ speed n B ∧ speed n B - B ≤ 2*B*(n:ℝ)⁻¹ := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hj : 0 < (n:ℝ)-1 := by linarith
  have hh : 0 < (n:ℝ) := by linarith
  have he := (speed_bound hn hb).2.2
  refine ⟨(le_div_iff₀ hj).mpr (by linarith only [hb]),?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ hh]
  linarith only [he]

end Tilt

end Matching

end FengWangKac.Boltzmann
