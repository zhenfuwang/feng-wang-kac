import FengWangKac.BoltzmannTiltCoreBound

/-! # Extending the likelihood comparison from energy balls to all velocities -/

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

def coreSlope (B L : ℝ) := 4*L + 20*B

theorem coreSlope_pos (hb : 1 ≤ B) (hl : 0 ≤ L) : 0 < coreSlope B L := by
  unfold coreSlope
  linarith only [hb,hl]

theorem discount_transport (hb : 1 ≤ B) (hr : 1 ≤ R) (hl : 0 ≤ L) (hd : 0 ≤ d)
    (he : energy p₂-energy p₁ ≤ 5*R*d)
    (hu : P p₁ ≤ exp (L*(4*R)*d) * P p₂) :
    core P B R p₁ ≤ exp (coreSlope B L*R*d) * core P B R p₂ := by
  have hs := coreSlope_pos hb hl
  have h₀ := zero_le_one.trans hr
  have hi : 1 ≤ exp (coreSlope B L*R*d) := one_le_exp_iff.mpr (by positivity)
  have hj : exp (-discount B R p₂) * P p₂ ≤ core P B R p₂ := by
    rw [mul_comm]
    exact le_max_right _ _
  refine max_le ((core_floor _ _ _ _).trans (le_mul_of_one_le_left
    (core_pos _ _ _ _).le hi)) ?_
  have h := discount_compare hb hr hd he
  have hv := mul_le_mul_of_nonneg_right hu (exp_pos (-discount B R p₁)).le
  have hw := mul_le_mul_of_nonneg_left hj
    (exp_pos (L*(4*R)*d-discount B R p₁+discount B R p₂)).le
  refine hv.trans (le_trans (le_of_eq ?_) (hw.trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (core_pos _ _ _ _).le)))
  · rw [← mul_assoc _ (exp (-discount B R p₂)),← exp_add,show
      L*(4*R)*d-discount B R p₁+discount B R p₂ + -discount B R p₂ =
        L*(4*R)*d + -discount B R p₁ by ring,exp_add]
    ring
  unfold coreSlope
  linarith only [h]

theorem core_variation (hb : 1 ≤ B) (hl : 0 ≤ L) (hR : 1 ≤ R)
    (hp : ∀ p, 1/2 ≤ P p) (hu : ∀ p, P p ≤ exp (B * pairSize p))
    (ht : ∀ v w z : Velocity, pairSize (v,w) ≤ (4*R)^2 → pairSize (v,z) ≤ (4*R)^2 →
      P (v,w) ≤ exp (L*(4*R)*‖z-w‖) * P (v,z)) (x y z : Velocity) :
    core P B R (x,y) ≤ exp (coreSlope B L*R*‖y-z‖)*core P B R (x,z) := by
  rw [norm_sub_rev]
  have h₀ := zero_le_one.trans hR
  have h₁ := coreSlope_pos hb hl
  have he : 1 ≤ exp (coreSlope B L*R*‖z-y‖) := one_le_exp_iff.mpr (by positivity)
  by_cases hh : 2*R^2 ≤ energy (x,y)
  · rw [core_outside hb hR (hu _) hh]
    exact (core_floor _ _ _ _).trans (le_mul_of_one_le_left (core_pos _ _ _ _).le he)
  rcases le_total ‖z-y‖ R with hd|hd
  · obtain ⟨h,h',he⟩ := core_coordinates hR (not_le.mp hh).le hd
    exact discount_transport hb hR hl (norm_nonneg _) he (ht x y z h h')
  have hk := mul_le_mul_of_nonneg_left hd (mul_nonneg h₁.le h₀)
  have hi := one_le_pow₀ hR (n := 2)
  have hj : 3*B*R^2+1 ≤ coreSlope B L*R*‖z-y‖ := by
    refine le_trans ?_ hk
    unfold coreSlope
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg R),one_le_mul_of_one_le_of_one_le hb hi]
  refine (core_bound hb hR (hp _) (hu _)).trans (le_trans ?_
    (mul_le_mul (exp_le_exp.mpr hj) (core_floor _ _ _ _) (by norm_num) (exp_pos _).le))
  rw [exp_add]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (3*B*R^2)).le]

end Tilt

end Matching

end FengWangKac.Boltzmann
