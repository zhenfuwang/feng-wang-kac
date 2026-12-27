import FengWangKac.BoltzmannPacketProfile

/-! # Uniform smooth tests for both packet concentration estimates -/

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
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

theorem axis_scale (R s : ℝ) : R • axis s = axis (R*s) := mul_smul R s (pole:Velocity) |>.symm

theorem separated_scale (hr : 0 < R) :
    R⁻¹ • (v-(0:Velocity)) ∈ separated a ↔ v ∈ separated (a*R) := by
  rw [sub_zero]
  constructor
  · intro h s
    have hx := h (R⁻¹*s)
    rw [← axis_scale,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
      le_inv_mul_iff₀ hr] at hx
    rwa [mul_comm] at hx
  intro h s
  have hx := h (R*s)
  rw [← axis_scale,show v-R • axis s = R • (R⁻¹ • v - axis s) by
      rw [smul_sub,smul_inv_smul₀ hr.ne'],norm_smul,Real.norm_of_nonneg hr.le,
    mul_comm a,mul_le_mul_iff_right₀ hr] at hx
  exact hx

theorem shell_test_scaled (hr : 1 ≤ R) (hc : Cover shellTest shellCore (separated (7/10)) C)
    (hp : 0 ≤ C) (hu : C ≤ B) :
    Cover (zoom R⁻¹ 0 shellTest) (zone R) (separated (7*R/10)) (B*R^2) := by
  have hR := zero_lt_one.trans_le hr
  refine scale_cover hc (inv_pos.mpr hR) ?_ ?_ ?_
  · intro v hv
    refine ⟨?_,(separated_scale hR).mpr ?_⟩
    · rw [sub_zero,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hR,mul_comm R]
      exact hv.1
    rw [show 3/4*R = 3*R/4 by ring]
    exact hv.2.2
  · intro v hv
    rw [show 7*R/10 = 7/10*R by ring]
    exact (separated_scale hR).mp hv
  exact mul_le_mul hu (pow_le_pow_left₀ (by positivity)
    ((inv_le_one_of_one_le₀ hr).trans hr) 2) (sq_nonneg _) (hp.trans hu)

theorem ball_test_scaled (hr : 0 < R) (z : Velocity)
    (hc : Cover ballBump (Metric.closedBall 0 144) (Metric.closedBall 0 146) C) (hu : C ≤ B) :
    Cover (zoom R z ballBump) (Metric.closedBall z (144/R)) (Metric.closedBall z (146/R)) (B*R^2) := by
  refine scale_cover hc hr ?_ ?_ (mul_le_mul_of_nonneg_right hu (sq_nonneg R))
  · intro v hv
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
    rwa [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ hr] at hv
  intro v hv
  rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ hr]
  rwa [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,mul_comm] at hv

theorem uniform_tests : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R →
    Cover (zoom R⁻¹ 0 shellTest) (zone R) (separated (7*R/10)) (B*R^2) ∧
    ∀ z : Velocity, Cover (zoom R z ballBump) (Metric.closedBall z (144/R))
      (Metric.closedBall z (146/R)) (B*R^2) := by
  obtain ⟨C,hp,hc⟩ := shell_cover
  obtain ⟨A,_,ha⟩ := ball_cover
  exact ⟨max C A,hp.trans (le_max_left _ _),fun R hr =>
    ⟨shell_test_scaled hr hc hp (le_max_left _ _),
      fun z => ball_test_scaled (zero_lt_one.trans_le hr) z ha (le_max_right _ _)⟩⟩

end Packets

end FengWangKac.Boltzmann
