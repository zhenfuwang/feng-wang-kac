import FengWangKac.BoltzmannBKWAngular
import FengWangKac.BoltzmannBKWDensity

/-! # The exact excess collision kernel for the explicit Maxwell profiles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann.BKW


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {x₁ y₁ : ℝ}

def pairFactor (T : ℝ) (p : Pair) := factor T (‖p.1‖^2) * factor T (‖p.2‖^2)

theorem pair_expansion (T : ℝ) (p : Pair) :
    pairFactor T p = constantTerm T^2 + constantTerm T * linearTerm T * energy p +
      linearTerm T^2 * (‖p.1‖^2 * ‖p.2‖^2) := by
  unfold pairFactor factor energy
  ring

theorem density_product (T : ℝ) (p : Pair) :
    product (density T) (density T) p = product (thermal T 0) (thermal T 0) p * pairFactor T p := by
  unfold product density pairFactor
  ring

theorem product_change (T : ℝ) (p : Pair) (σ : Direction) :
    product (density T) (density T) (outgoing p σ) - product (density T) (density T) p =
      product (thermal T 0) (thermal T 0) p * linearTerm T^2 * change p σ := by
  rw [density_product,density_product,thermal_equilibrium T 0 p σ,
    pair_expansion,pair_expansion,energy_outgoing,← outgoing_change]
  ring

theorem excess_mass (h : Admissible T) (hb : b.Cutoff) (p : Pair) :
    excess (full b 0) (density T) p * product (density T) (density T) p =
      b.betaTwo * linearTerm T^2 * product (thermal T 0) (thermal T 0) p * shape p := by
  rw [excess_product h.positive,Jump.generator]
  let A := product (thermal T 0) (thermal T 0) p * linearTerm T^2
  refine Eq.trans (b := ∫ σ, A * (full b 0 (p,σ) * change p σ) ∂surface) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with σ
    rw [Jump.move,Rate.pair_target]
    change full b 0 (p,σ) * (product (density T) (density T) (outgoing p σ) -
      product (density T) (density T) p) = _
    rw [product_change,mul_left_comm]
  rw [integral_const_mul,change_integral hb]
  unfold A
  ring

theorem excess_eq (h : Admissible T) (hb : b.Cutoff) (p : Pair) :
    excess (full b 0) (density T) p = b.betaTwo * linearTerm T^2 * shape p / pairFactor T p := by
  have hp : 0 < pairFactor T p := mul_pos (h.factor_pos (sq_nonneg _)) (h.factor_pos (sq_nonneg _))
  have he := excess_mass h hb p
  rw [density_product] at he
  apply (eq_div_iff hp.ne').mpr
  apply mul_right_cancel₀ (product_pos (thermal_density h.pos 0) p).ne'
  rw [mul_assoc,mul_comm (pairFactor T p),he]
  ring

theorem shape_bound (p : Pair) : |shape p| ≤ energy p^2/4 := by
  have hi := inner_squared_le p.1 p.2
  unfold shape gram energy imbalance
  refine abs_le.mpr ⟨?_,?_⟩
  · nlinarith only [sq_nonneg (‖p.1‖^2-‖p.2‖^2),sq_nonneg ⟪p.1,p.2⟫_ℝ,
      sq_nonneg (‖p.1‖*‖p.2‖)]
  nlinarith only [hi,sq_nonneg (‖p.1‖*‖p.2‖)]

theorem excess_bound (h : Admissible T) (hb : b.Cutoff) (p : Pair) :
    |excess (full b 0) (density T) p| ≤
      b.betaTwo * (linearTerm T / constantTerm T) * energy p := by
  have ha := h.constant_pos
  have hc := h.linear_pos
  have hu := energy_nonneg p
  have hβ := b.second_pos
  have hp : 0 < pairFactor T p := mul_pos (h.factor_pos (sq_nonneg _)) (h.factor_pos (sq_nonneg _))
  have hl : constantTerm T * linearTerm T * energy p ≤ pairFactor T p := by
    rw [pair_expansion]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  rw [excess_eq h hb,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by positivity :
    0 < b.betaTwo * linearTerm T^2),div_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left ((shape_bound p).trans
    (show energy p^2/4 ≤ energy p^2 by linarith only [sq_nonneg (energy p)]))
    (by positivity : 0 ≤ b.betaTwo * linearTerm T^2)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ b.betaTwo * (linearTerm T / constantTerm T) * energy p))
  field_simp

end FengWangKac.Boltzmann.BKW
