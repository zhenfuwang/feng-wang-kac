import FengWangKac.BoltzmannFourier

/-! # A global third-order remainder for the complex phase -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

def phasePolynomial (r : ℝ) : ℂ :=
  1 - (r:ℂ) * Complex.I - ↑(r^2) / (2:ℂ)

theorem phase_taylor (r : ℝ) :
    ‖phase r - phasePolynomial r‖ ≤ 4*|r|^3 := by
  let z := (↑(-r) : ℂ)*Complex.I
  have hz : ‖z‖ = |r| := by simp [z]
  by_cases hr : |r| ≤ 1
  · have he : phasePolynomial r = ∑ j ∈ Finset.range 3, z^j / j.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial,phasePolynomial,z,mul_pow,Complex.I_sq]
      ring
    rw [he]
    refine (Complex.exp_bound (hz.trans_le hr) (n := 3) (by decide)).trans ?_
    rw [hz,mul_comm (4:ℝ)]
    gcongr
    norm_num [Nat.factorial]
  have hx : 1 ≤ |r| := le_of_not_ge hr
  have hx' : |r| ≤ |r|^2 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hx (show 1 ≤ (2:ℕ) by decide))
  have hx'' : |r|^2 ≤ |r|^3 := pow_le_pow_right₀ hx (by decide)
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm,phasePolynomial]
  have he := norm_sub_le (1-(r:ℂ)*Complex.I) (↑(r^2) / (2:ℂ))
  have hh := norm_sub_le (1:ℂ) ((r:ℂ)*Complex.I)
  simp only [norm_div,norm_mul,norm_one,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_pow,Complex.norm_ofNat] at he hh
  linarith only [he,hh,hx,hx',hx'']

end FengWangKac.Boltzmann
