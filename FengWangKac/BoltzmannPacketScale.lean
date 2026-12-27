import FengWangKac.BoltzmannMatchingTrade

/-! # Packet masses, collision intensities and observation windows -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}

def scale (j : ℕ) : ℝ := 1000^j
def packetMass (R : ℝ) := exp (-R^2)
def intensity (γ R : ℝ) := packetMass R ^ 2 * R ^ γ
def window (R : ℝ) := Icc (exp (-16*1000^2*R^2)) (exp (-12*R^2))

theorem scale_one (j : ℕ) : 1 ≤ scale j := one_le_pow₀ (by norm_num)
theorem scale_pos (j : ℕ) : 0 < scale j := zero_lt_one.trans_le (scale_one j)
theorem scale_succ (j : ℕ) : scale (j+1) = scale j * 1000 := pow_succ _ _
theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
theorem scale_strict : StrictMono scale := pow_right_strictMono₀ (by norm_num)

theorem intensity_pos (γ : ℝ) (hr : 0 < R) : 0 < intensity γ R := by
  unfold intensity packetMass
  positivity

theorem intensity_eq (γ R : ℝ) : intensity γ R = exp (-2*R^2)*R^γ := by
  unfold intensity packetMass
  rw [sq (exp _),← exp_add]
  ring_nf

theorem intensity_le (hγ : γ ≤ 0) (hr : 1 ≤ R) : intensity γ R ≤ 1 := by
  rw [intensity_eq]
  exact mul_le_one₀ (exp_le_one_iff.mpr (by nlinarith)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hr hγ)

theorem intensity_lower (hγ : VerySoft γ) (hr : 1 ≤ R) :
    exp (-2*R^2)/R^3 ≤ intensity γ R := by
  rw [intensity_eq,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  convert Real.rpow_le_rpow_of_exponent_le hr hγ.1.le using 1
  rw [Real.rpow_neg (by linarith : 0 ≤ R)]
  norm_num

theorem time_bounds (ht : t ∈ window R) : t ∈ Ioc (0:ℝ) 1 :=
  ⟨(exp_pos _).trans_le ht.1,ht.2.trans (exp_le_one_iff.mpr (by nlinarith))⟩

theorem time_root (ht : t ∈ window R) : √t ≤ exp (-6*R^2) := by
  apply sqrt_le_iff.mpr
  refine ⟨(exp_pos _).le,ht.2.trans_eq ?_⟩
  rw [sq (exp _),← exp_add]
  ring_nf

theorem polynomial_absorb (m : ℕ) (C : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, C * R^m * exp (-a*R^2) ≤ c := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m:ℝ)/2) a ha).comp
    (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have H := (tendsto_const_nhds (x := C)).mul h
  rw [mul_zero] at H
  filter_upwards [H.eventually (ge_mem_nhds hc),eventually_ge_atTop (0:ℝ)] with R hu hr
  change C*((R^2:ℝ)^((m:ℝ)/2)*exp (-a*R^2)) ≤ c at hu
  rw [← Real.rpow_natCast_mul hr,show ((2:ℕ):ℝ)*(m/2:ℝ) = m by push_cast; ring,
    Real.rpow_natCast,← mul_assoc] at hu
  exact hu

end Packets

end FengWangKac.Boltzmann
