import FengWangKac.BoltzmannLongFlip

/-! # The mild angular cutoff bounds for the symmetrically unfolded kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def mildMoment (b : Angular) (γ : ℝ) (r : ℝ) (e : Direction) :=
  ∫ σ, r^γ * secondWeight b (dot e σ) ∂surface

structure MildKernel (b : Angular) (γ : ℝ) : Prop where
  range : γ ∈ Ico (-4:ℝ) 0
  even : ∀ c, b (-c) = b c
  positive : ∀ e : Direction, ∀ᵐ σ ∂surface, 0 < b (dot e σ)
  bounds : ∃ A > 0, ∀ r > 0, ∀ e : Direction,
    A*(1+r^2)^(γ/2) ≤ mildMoment b γ r e ∧ mildMoment b γ r e ≤ A*r^γ

theorem mild_kernel (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    MildKernel (unfolded b) γ := by
  refine ⟨⟨by linarith [hγ.1],by linarith [hγ.2]⟩,unfolded_even b,
    symmetric_positive hb,b.betaTwo,b.second_pos,fun r hr e => ?_⟩
  have he : mildMoment (unfolded b) γ r e = b.betaTwo*r^γ := by
    rw [mildMoment,integral_const_mul]
    change r^γ * (∫ σ, secondWeight (symmetric b) (dot e σ) ∂surface) = _
    rw [symmetric_second,mul_comm]
  rw [he]
  refine ⟨mul_le_mul_of_nonneg_left ?_ b.second_pos.le,le_rfl⟩
  have hh : (r^2)^(γ/2) = r^γ := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
    congr 1
    ring
  rw [← hh]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [hγ.2])

end LongTime

end FengWangKac.Boltzmann
