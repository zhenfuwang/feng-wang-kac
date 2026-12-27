import FengWangKac.BoltzmannTiltDifferences

/-! # Product rules retaining a single mixed difference -/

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

def firstProduct (M : ℝ) := M*(1+2*M)+M
def mixedProduct (M D : ℝ) := D*(1+2*M)^2+2*M^2*(1+2*M)+D

theorem Differences.growth (h : Differences P M D) (p u : Pair) (hu : ‖u‖ ≤ 2) :
    P (p+u) ≤ (1+2*M)*P p := by
  have hi := (le_abs_self _).trans (h.first p u hu)
  linarith only [hi,mul_le_mul_of_nonneg_left hu (mul_nonneg h.first_nonneg (h.positive p))]

theorem Differences.product_first (h : Differences P M D) (g : Differences Q M D)
    (p u : Pair) (hu : ‖u‖ ≤ 2) :
    |P (p+u)*Q (p+u)-P p*Q p| ≤ firstProduct M*‖u‖*(P p*Q p) := by
  have ha := mul_le_mul (h.first p u hu) (g.growth p u hu) (g.positive _)
    ((abs_nonneg _).trans (h.first p u hu))
  have hb := mul_le_mul_of_nonneg_left (g.first p u hu) (h.positive p)
  rw [show P (p+u)*Q (p+u)-P p*Q p =
    (P (p+u)-P p)*Q (p+u) + P p*(Q (p+u)-Q p) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (g.positive _),abs_of_nonneg (h.positive _)]
  unfold firstProduct
  linarith only [ha,hb]

theorem mixed_product_identity (a b c d x y z w : ℝ) :
    (d*w-c*z)-(b*y-a*x) =
      ((d-c)-(b-a))*w + (b-a)*(w-y) + (c-a)*(w-z) + a*((w-z)-(y-x)) := by ring

theorem mixed_product_bound (a b c d x y z w : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (h₁ : |(d-c)-(b-a)| * w ≤ A) (h₂ : |b-a| * |w-y| ≤ B)
    (h₃ : |c-a| * |w-z| ≤ C) (h₄ : a * |(w-z)-(y-x)| ≤ D) :
    |(d*w-c*z)-(b*y-a*x)| ≤ A+B+C+D := by
  rw [mixed_product_identity]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rwa [abs_mul,abs_of_nonneg hw]
  · rwa [abs_mul]
  · rwa [abs_mul]
  rwa [abs_mul,abs_of_nonneg ha]

theorem Differences.product_mixed (h : Differences P M D) (g : Differences Q M D)
    (p u v : Pair) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    |(P (p+v+u)*Q (p+v+u)-P (p+v)*Q (p+v))-(P (p+u)*Q (p+u)-P p*Q p)| ≤
      mixedProduct M D*‖u‖*‖v‖*(P p*Q p) := by
  have hm := h.first_nonneg
  have hg := (g.growth (p+v) u hu).trans
    (mul_le_mul_of_nonneg_left (g.growth p v hv) (by positivity))
  have h₁ := mul_le_mul (h.mixed p u v hu hv) hg (g.positive _)
    ((abs_nonneg _).trans (h.mixed p u v hu hv))
  have hx (i j : Pair) (hi : ‖i‖ ≤ 2) (hj : ‖j‖ ≤ 2) :=
    mul_le_mul (h.first p i hi) ((g.first (p+i) j hj).trans
      (mul_le_mul_of_nonneg_left (g.growth p i hi) (by positivity))) (abs_nonneg _)
      ((abs_nonneg _).trans (h.first p i hi))
  have h₂ := hx u v hu hv
  rw [add_right_comm p u v] at h₂
  have h₄ := mul_le_mul_of_nonneg_left (g.mixed p u v hu hv) (h.positive p)
  refine (mixed_product_bound _ _ _ _ _ _ _ _ (h.positive _) (g.positive _)
    h₁ h₂ (hx v u hv hu) h₄).trans_eq ?_
  unfold mixedProduct
  ring

theorem Differences.mul (h : Differences P M D) (g : Differences Q M D) :
    Differences (fun p => P p*Q p) (firstProduct M) (mixedProduct M D) := by
  have hm := h.first_nonneg
  have hd := h.mixed_nonneg
  exact ⟨by unfold firstProduct; positivity,by unfold mixedProduct; positivity,
    fun _ => mul_nonneg (h.positive _) (g.positive _),h.product_first g,h.product_mixed g⟩

end Tilt

end Matching

end FengWangKac.Boltzmann
