import FengWangKac.BoltzmannRegularSlice
import FengWangKac.BoltzmannProductMirror

/-! # The logarithmic increment and the relative gain at a collision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

theorem log_fraction_le (hx : m ≤ x₁) (hy : m ≤ y₁) (hm : 0 < m) :
    |log (x₁/y₁)| ≤ |x₁-y₁|/m := by
  have hp := hm.trans_le hx
  have hq := hm.trans_le hy
  have hb (x y : ℝ) (h : 0 < x) (h' : m ≤ y) : log (x/y) ≤ |x-y|/m := by
    have hh := hm.trans_le h'
    refine (log_le_sub_one_of_pos (div_pos h hh)).trans ?_
    rw [show x/y-1 = (x-y)/y by rw [sub_div,div_self hh.ne']]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hh.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm h')
  refine abs_le.mpr ⟨neg_le.mp ?_,hb _ _ hp hy⟩
  rw [← Real.log_inv,inv_div,abs_sub_comm]
  exact hb _ _ hq hx

theorem log_fraction_error (hx : m ≤ x₁) (hy : m ≤ y₁) (hm : 0 < m) :
    |log (x₁/y₁) - (x₁/y₁-1)| ≤ (|x₁-y₁|/m)^2 := by
  have hp := hm.trans_le hx
  have hq := hm.trans_le hy
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_sub_one_of_pos (div_pos hp hq))),
    neg_sub,sub_eq_add_neg,← Real.log_inv,inv_div]
  refine (add_le_add (le_refl _) (log_le_sub_one_of_pos (div_pos hq hp))).trans ?_
  rw [div_pow,sq_abs]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (sq_nonneg (x₁-y₁)) (sq_pos_of_pos hm)
    (show m^2 ≤ x₁*y₁ by rw [sq]; exact mul_le_mul hx hy hm.le hp.le))
  field_simp
  ring

def softScale (m L : ℝ) := 5*L^2/m^2
def logIncrement (f : Velocity → ℝ) (p : Pair) (σ : Direction) := log (gainRatio f (p,σ))

theorem softScale_nonneg (m L : ℝ) : 0 ≤ softScale m L := by unfold softScale; positivity

namespace RegularSlice

theorem log_increment (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    |logIncrement f p σ| ≤ softScale m L * speed p * ‖shift p σ‖ := by
  rw [logIncrement,h.ratio_eq,gainRatio,after,before]
  refine (log_fraction_le (h.pair_lower _) (h.pair_lower _) (sq_pos_of_pos h.floor)).trans ?_
  exact (div_le_div_of_nonneg_right (h.regular.product_flux p σ) (sq_nonneg m)).trans_eq
    (by unfold softScale; ring)

theorem gain_difference (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    gainRatio f (p,σ) - 1 = productFlux (relativeProfile a f) p σ /
      product (relativeProfile a f) (relativeProfile a f) p := by
  rw [h.ratio_eq,gainRatio,after,before,productFlux,sub_div,div_self]
  exact ((sq_pos_of_pos h.floor).trans_le (h.pair_lower _)).ne'

theorem log_remainder (h : RegularSlice f a m L) (p : Pair) (σ : Direction) :
    |logIncrement f p σ - (gainRatio f (p,σ)-1)| ≤ (softScale m L * ‖shift p σ‖)^2 := by
  rw [logIncrement,h.ratio_eq,gainRatio,after,before]
  refine (log_fraction_error (h.pair_lower _) (h.pair_lower _) (sq_pos_of_pos h.floor)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  refine (div_le_div_of_nonneg_right (h.regular.product_shift p σ) (sq_nonneg m)).trans ?_
  rw [softScale,div_mul_eq_mul_div]
  have hp := mul_nonneg (sq_nonneg L) (norm_nonneg (shift p σ))
  exact div_le_div_of_nonneg_right (by linarith only [hp]) (sq_nonneg m)

end RegularSlice

end FengWangKac.Boltzmann
