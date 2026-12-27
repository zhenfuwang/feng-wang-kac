import FengWangKac.BoltzmannPacketZoom

/-! # Compact smooth majorants of a transverse shell and a ball -/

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

def outerBump : ContDiffBump (0:Velocity) := ⟨2,3,by norm_num,by norm_num⟩
def innerBump : ContDiffBump (0:Velocity) := ⟨7/10,3/4,by norm_num,by norm_num⟩
def ballBump : ContDiffBump (0:Velocity) := ⟨144,146,by norm_num,by norm_num⟩

def perp (v : Velocity) := v - axis (coord v)
def shellTest (v : Velocity) := outerBump v * (1 - innerBump (perp v))
def shellCore := {v : Velocity | ‖v‖ ≤ 2 ∧ v ∈ separated (3/4)}

theorem perp_minimum (v : Velocity) (s : ℝ) : ‖perp v‖ ≤ ‖v-axis s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [perp,axis_distance,axis_distance]
  linarith only [sq_nonneg (s-coord v)]

theorem shell_smooth : ContDiff ℝ ∞ shellTest := by
  have hc : ContDiff ℝ ∞ coord := (innerSL ℝ (pole:Velocity)).contDiff
  have hp : ContDiff ℝ ∞ perp := contDiff_id.sub (hc.smul contDiff_const)
  exact outerBump.contDiff.mul (contDiff_const.sub (innerBump.contDiff.comp hp))

theorem shell_compact : HasCompactSupport shellTest := outerBump.hasCompactSupport.mul_right

theorem shell_cover : ∃ C : ℝ, 0 ≤ C ∧ Cover shellTest shellCore (separated (7/10)) C := by
  obtain ⟨C,hc⟩ := test_bound (shell_smooth.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) shell_compact
  refine ⟨C,hc.nonneg,⟨⟨?_,?_⟩,?_,shell_smooth,shell_compact,hc.second⟩⟩
  · intro v
    exact ⟨mul_nonneg outerBump.nonneg (sub_nonneg.mpr innerBump.le_one),
      mul_le_one₀ outerBump.le_one (sub_nonneg.mpr innerBump.le_one)
        (sub_le_self _ innerBump.nonneg)⟩
  · intro v hv s
    refine le_trans ?_ (perp_minimum v s)
    by_contra! he
    have hi : innerBump (perp v) = 1 :=
      innerBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact he.le)
    exact hv (by rw [shellTest,hi,sub_self,mul_zero])
  intro v hv
  have ho : outerBump v = 1 :=
    outerBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact hv.1)
  have hi : innerBump (perp v) = 0 :=
    innerBump.zero_of_le_dist (by rw [dist_zero_right]; exact hv.2 (coord v))
  rw [shellTest,ho,hi,sub_zero,mul_one]

theorem ball_cover : ∃ C : ℝ, 0 ≤ C ∧
    Cover ballBump (Metric.closedBall 0 144) (Metric.closedBall 0 146) C := by
  obtain ⟨C,hc⟩ := test_bound ballBump.contDiff ballBump.hasCompactSupport
  refine ⟨C,hc.nonneg,⟨⟨fun v => ⟨ballBump.nonneg,ballBump.le_one⟩,?_⟩,
    fun _ hv => ballBump.one_of_mem_closedBall hv,ballBump.contDiff,
    ballBump.hasCompactSupport,hc.second⟩⟩
  intro v hv
  exact Metric.mem_closedBall.mpr (le_of_not_gt fun hh => hv (ballBump.zero_of_le_dist hh.le))

end Packets

end FengWangKac.Boltzmann
