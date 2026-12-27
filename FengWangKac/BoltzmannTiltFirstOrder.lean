import FengWangKac.BoltzmannCubicRate

/-! # A first-order expansion at the initial density suffices for the retained step -/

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

/-- The remainder in the expansion for the full noncutoff equation. -/
def firstError (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) (t : ℝ) (x : Velocity) :=
  |g x - (f x + t * softQ b γ f x)|

/-- An integrated Taylor estimate at zero. This requires no control of logarithmic
derivatives of the solution at positive times. -/
structure QuadraticStart (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (u : ℝ → Velocity → ℝ) (T M : ℝ) : Prop where
  nonneg : 0 ≤ M
  remainder : ∀ t ∈ Icc (0:ℝ) T,
    Expected volume (firstError b γ f (u t) t) (M * t^2)

theorem first_reference (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (hu : ShortReference u₀ T₀ c₁ A₁)
    (he : QuadraticStart b₀ γ f u₀ T₀ M) (ht : t ∈ Icc (0:ℝ) T₀)
    (hl : rateClock b₀*t ≤ 1/2) (R : ℝ)
    (hs : 2*relativePrice b₀ L C R*t ≤ s)
    (hd : M*t^2 + t*(fluxPrice b₀ L C a * farScale a R)*weightMass (a/8) ≤ d) :
    ReferenceError (forward (retained b₀ γ) f t) (u₀ t) s d := by
  have ha := hf.bounds.decay
  have hj := hf.logControl.nonneg
  have hc := hf.bounds.upper_pos.le
  have hp := relativePrice_nonneg b₀ hj hc R
  have hv := mul_nonneg ht.1 (mul_nonneg (fluxPrice_nonneg b₀ hj C ha)
    (farScale_pos a R).le)
  have hh := he.remainder t ht
  have hw := (weight_int (by positivity : 0 < a/8)).const_mul
    (t*(fluxPrice b₀ L C a * farScale a R))
  refine ⟨fun x => firstError b₀ γ f (u₀ t) t x +
    t*(fluxPrice b₀ L C a * farScale a R)*weight (a/8) x,
    hh.integrable.add'' hw,?_,?_⟩
  · rw [integral_add hh.integrable hw,integral_const_mul]
    exact (add_le_add hh.le le_rfl).trans hd
  filter_upwards [forward_lower (retained_clock hb hγ) hf.density (slice_test hf) ht.1 hl]
    with x hx
  refine ⟨add_nonneg (abs_nonneg _) (mul_nonneg hv (weight_pos _ _).le),?_⟩
  have hu' := (hu.density t ht).pos x
  have hi := hf.density.pos x
  have h₀ := mul_nonneg hp ht.1
  have h₁ : 0 ≤ forward (retained b₀ γ) f t x + u₀ t x := by
    linarith only [hx,hu',hi]
  have hs' : relativePrice b₀ L C R*t*f x ≤
      s*(forward (retained b₀ γ) f t x + u₀ t x) := by
    linarith only [mul_le_mul_of_nonneg_right hs h₁,mul_le_mul_of_nonneg_left hx h₀,
      mul_nonneg h₀ hu'.le]
  have hr := mul_le_mul_of_nonneg_left (retained_remainder hb hγ hf R x) ht.1
  have hq : |(f x + t * softQ b₀ γ f x) - forward (retained b₀ γ) f t x| ≤
      relativePrice b₀ L C R*t*f x + t*(fluxPrice b₀ L C a * farScale a R)*weight (a/8) x := by
    rw [forward,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg ht.1]
    exact hr.trans_eq (by ring)
  rw [abs_sub_comm,firstError]
  refine (abs_sub_le _ (f x + t * softQ b₀ γ f x) _).trans ?_
  linarith only [hs',hq]

end Tilt

end Matching

end FengWangKac.Boltzmann
