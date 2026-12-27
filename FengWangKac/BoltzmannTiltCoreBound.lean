import FengWangKac.BoltzmannTiltDiscount
import FengWangKac.BoltzmannNearGain

/-! # Boundedness and spatial estimates for the discounted likelihood -/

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

theorem core_bound (hb : 1 ≤ B) (hr : 1 ≤ R) (hp : 1/2 ≤ P p₀)
    (hu : P p₀ ≤ exp (B * pairSize p₀)) : core P B R p₀ ≤ exp (3*B*R^2) := by
  have h₀ := zero_le_one.trans hb
  by_cases he : 2*R^2 ≤ energy p₀
  · rw [core_outside hb hr hu he]
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (one_le_exp_iff.mpr (by positivity))
  refine (core_le hb hp R).trans (hu.trans (exp_le_exp.mpr ?_))
  have hh : pairSize p₀ ≤ 3*R^2 := by
    unfold pairSize
    linarith only [one_le_pow₀ hr (n := 2),he]
  linarith only [mul_le_mul_of_nonneg_left hh h₀]

theorem core_test (hb : 1 ≤ B) (hr : 1 ≤ R) (hm : Measurable P)
    (hp : ∀ p, 1/2 ≤ P p) (hu : ∀ p, P p ≤ exp (B * pairSize p)) :
    Test (core P B R) := by
  refine ⟨?_,exp (3*B*R^2),fun p => ?_⟩
  · have he := continuous_energy.measurable
    unfold core discount
    fun_prop
  rw [abs_of_pos (core_pos _ _ _ _)]
  exact core_bound hb hr (hp p) (hu p)

theorem core_coordinates (hr : 1 ≤ R) (hp : energy (x,y) ≤ 2*R^2) (hd : ‖z-y‖ ≤ R) :
    pairSize (x,y) ≤ (4*R)^2 ∧ pairSize (x,z) ≤ (4*R)^2 ∧
      energy (x,z)-energy (x,y) ≤ 5*R*‖z-y‖ := by
  have h₀ := zero_le_one.trans hr
  have hh := one_le_pow₀ hr (n := 2)
  have hu := energy_components (p := (x,y)) (by positivity : 0 ≤ 2*R)
    (by linarith only [hp,hh] : energy (x,y) ≤ (2*R)^2)
  have hz : ‖z‖ ≤ 3*R := by
    linarith only [norm_le_norm_sub_add z y,hd,show ‖y‖ ≤ 2*R from hu.2]
  have hv := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have he : ‖z‖-‖y‖ ≤ ‖z-y‖ := (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
  have hs : ‖z‖+‖y‖ ≤ 5*R := by linarith only [hz,show ‖y‖ ≤ 2*R from hu.2]
  have hi := mul_le_mul he hs (by positivity) (norm_nonneg _)
  have hx := pow_le_pow_left₀ (norm_nonneg x) hu.1 2
  refine ⟨?_,?_,?_⟩
  · unfold pairSize
    linarith only [hp,hh]
  · simp only [pairSize,energy]
    linarith only [hx,hv,hh]
  simp only [energy]
  linarith only [hi]

theorem discount_compare (hb : 1 ≤ B) (hr : 1 ≤ R) (hd : 0 ≤ d)
    (he : energy p₂-energy p₁ ≤ 5*R*d) :
    discount B R p₂ - discount B R p₁ ≤ 20*B*R*d := by
  have h₀ := zero_le_one.trans hb
  have h₁ := zero_le_one.trans hr
  have h : max 0 (energy p₂ - R^2) ≤ max 0 (energy p₁ - R^2) + 5*R*d := by
    refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
    linarith only [he,le_max_right (0:ℝ) (energy p₁ - R^2)]
  unfold discount
  linarith only [mul_le_mul_of_nonneg_left h h₀]

end Tilt

end Matching

end FengWangKac.Boltzmann
