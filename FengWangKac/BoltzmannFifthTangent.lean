import FengWangKac.BoltzmannRelaxationDrift
import FengWangKac.BoltzmannHSLwrUniform

/-! # A tangent inequality for the fifth moment at fixed pair energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}

def fifthValue (S x : ℝ) := (5*S^2*x - x^5)/4
def contrast (S x : ℝ) := 2*S*x^2 - x^4
def slope (S x : ℝ) := 5*(S+x^2)/(16*x)

def remainder (S x y : ℝ) := x^4 + 2*x^3*y + 3*x^2*y^2 - 5*x^2*S +
  4*x*y^3 - 10*x*y*S - 5*y^2*S + 10*S^2

theorem remainder_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : S ≤ x^2) (hb : S ≤ y^2) :
    0 ≤ remainder S x y := by
  rcases le_total x y with h|h
  · obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le h
    have ht : 0 ≤ x^2-S := sub_nonneg.mpr ha
    rw [show remainder S x (x+d) =
        10*x^2*d^2 + 4*x*d^3 + 20*x*d*(x^2-S) + 5*d^2*(x^2-S) + 10*(x^2-S)^2 by
      unfold remainder;ring]
    positivity
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le h
  have ht : 0 ≤ y^2-S := sub_nonneg.mpr hb
  rw [show remainder S (y+d) y =
      10*y^2*d^2 + 6*y*d^3 + 20*y*d*(y^2-S) + d^4 + 5*d^2*(y^2-S) + 10*(y^2-S)^2 by
    unfold remainder;ring]
  positivity

theorem tangent (hx : 0 < x) (hy : 0 ≤ y) (ha : S ≤ x^2) (hb : S ≤ y^2) :
    fifthValue S y - fifthValue S x ≤ slope S x * (contrast S y - contrast S x) := by
  rw [slope,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hu := mul_nonneg (sq_nonneg (x-y)) (remainder_nonneg hx.le hy ha hb)
  unfold remainder at hu
  unfold fifthValue contrast
  linarith only [hu]

theorem fifth_eq (x y : ℝ) :
    x^5 + y^5 = fifthValue (x^2+y^2) (x+y) := by unfold fifthValue; ring

theorem contrast_eq (x y : ℝ) :
    (x^2-y^2)^2 = contrast (x^2+y^2) (x+y) := by unfold contrast; ring

theorem slope_bounds (hx : 0 < X) (hy : 0 ≤ Y) (he : Y ≤ X) :
    slope (X^2+Y^2) (X+Y) ∈ Set.Icc (X/4) (2*X) := by
  rw [slope,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left he hx.le,mul_nonneg hx.le hy]

end Late
end FengWangKac.Boltzmann
