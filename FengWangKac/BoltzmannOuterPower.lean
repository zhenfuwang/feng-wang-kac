import FengWangKac.BoltzmannSeparatedEnergy

/-! # Polynomial control of the radial singularity outside the diagonal zone -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

def radialPower (γ : ℝ) := 2 / (γ+3)

theorem radialPower_pos (hγ : VerySoft γ) : 0 < radialPower γ :=
  div_pos two_pos (by linarith [hγ.1])

theorem radialFactor_above (hγ : VerySoft γ) (hr : 1 ≤ r) : radialFactor γ r ≤ 1 := by
  rw [radialFactor_eq γ (one_pos.trans_le hr)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith [hγ.2])

theorem radialFactor_outer (hγ : VerySoft γ) (hp : ¬ DiagonalZone γ p) :
    radialFactor γ (speed p) ≤ pairSize p^(radialPower γ) := by
  have hr := speed_nonneg p
  have hu := pairSize_pos p
  have ht : 0 < γ+3 := by linarith [hγ.1]
  rcases le_or_gt 1 (speed p) with he|he
  · exact (radialFactor_above hγ he).trans
      (Real.one_le_rpow (pairSize_one _) (radialPower_pos hγ).le)
  have hz : 1 < pairSize p^2 * speed p^(γ+3) :=
    lt_of_not_ge fun h => hp ⟨he.le,h⟩
  have hs : 0 < speed p := hr.lt_of_ne fun h => by
    rw [← h,Real.zero_rpow ht.ne',mul_zero] at hz
    exact one_pos.not_ge hz.le
  have hi : (speed p)⁻¹ ≤ pairSize p^(radialPower γ) := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) ht).mp
    rw [Real.inv_rpow hr,← Real.rpow_mul hu.le,radialPower,div_mul_cancel₀ _ ht.ne',
      Real.rpow_two,← one_div,div_le_iff₀ (Real.rpow_pos_of_pos hs _)]
    exact hz.le
  rw [← one_div,div_le_iff₀ hs] at hi
  exact (le_div_iff₀ hs).mpr (radialFactor_times_speed hγ.1.le hr he.le) |>.trans
    ((div_le_iff₀ hs).mpr hi)

theorem polynomial_absorption (hs : 0 < s) (hd : 0 < δ) (hx : 0 < x₁) :
    x₁^s ≤ (s/δ)^s * exp (δ*x₁) := by
  rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos (div_pos hs hd),← exp_add,
    Real.exp_le_exp]
  have he := Real.log_le_sub_one_of_pos (div_pos hx (div_pos hs hd))
  rw [Real.log_div hx.ne' (div_pos hs hd).ne'] at he
  have ht := mul_le_mul_of_nonneg_right he hs.le
  rw [sub_mul,sub_mul,div_div_eq_mul_div,div_mul_cancel₀ _ hs.ne'] at ht
  linarith only [ht,hs]

end FengWangKac.Boltzmann
