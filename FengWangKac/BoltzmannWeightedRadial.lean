import FengWangKac.BoltzmannDensityError

/-! # Uniform radial integrals in the very soft regime -/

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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

open MomentGrowth

def weightedRadial (a γ : ℝ) (v w : Velocity) := pairBell a (v,w) * radialFactor γ ‖v-w‖

theorem weightedRadial_nonneg (a γ : ℝ) (v w : Velocity) : 0 ≤ weightedRadial a γ v w :=
  mul_nonneg (exp_pos _).le (radialFactor_nonneg _ (norm_nonneg _))

theorem pairBell_le_one (ha : 0 < a) (p : Pair) : pairBell a p ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (energy_nonneg p))

theorem weightedRadial_le (ha : 0 < a) (hγ : VerySoft γ) (v w : Velocity) :
    weightedRadial a γ v w ≤ fluxEnvelope a v w := by
  rcases le_total 1 ‖v-w‖ with h | h
  · exact (mul_le_of_le_one_right (exp_pos _).le (radialFactor_above hγ h)).trans
      ((pairBell_right ha (v,w)).trans (gaussian_le_fluxEnvelope _ _ _))
  refine (mul_le_of_le_one_left (radialFactor_nonneg γ (norm_nonneg _))
    (pairBell_le_one ha (v,w))).trans ?_
  have hx : v-w ∈ Metric.closedBall (0:Velocity) 1 := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  rw [fluxEnvelope,fluxSingularity,indicator_of_mem hx]
  refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
  simpa only [one_rpow,one_mul] using radialFactor_small hγ.1.le (norm_nonneg _) h

theorem weightedRadial_measurable (a γ : ℝ) (v : Velocity) : Measurable (weightedRadial a γ v) := by
  unfold weightedRadial pairBell energy radialFactor
  fun_prop

theorem weightedRadial_mean (ha : 0 < a) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (weightedRadial a γ v) (fluxEnvelopeMass a) := by
  have hf : Expected volume (fluxEnvelope a v) (fluxEnvelopeMass a) :=
    ⟨fluxEnvelope_integrable ha v,(integral_fluxEnvelope ha v).le⟩
  exact hf.mono (weightedRadial_measurable _ _ _) (weightedRadial_nonneg _ _ _)
    (weightedRadial_le ha hγ v)

theorem weightedRadial_near (ha : 0 < a) (hγ : VerySoft γ) (hR : 0 < R) (v : Velocity) :
    Expected volume ((Metric.closedBall v R).indicator (weightedRadial a γ v))
      ((∫ z, fluxSingularity z) * R^(γ+5)) := by
  have hs : Integrable (singular R) := integrable_inverse_square_ball R
  have hi : Integrable (fun w => singular R (v-w)) := (integrable_comp_sub_left _ v).mpr hs
  have hh : Expected volume (fun w => R^(γ+4)*singular R (v-w))
      ((∫ z, fluxSingularity z) * R^(γ+5)) := by
    refine ⟨hi.const_mul _,le_of_eq ?_⟩
    rw [integral_const_mul,integral_sub_left_eq_self (singular R),singular_mass hR,
      show γ+5 = γ+4+1 by ring,Real.rpow_add_one hR.ne']
    ring
  refine hh.mono ((weightedRadial_measurable _ _ _).indicator Metric.isClosed_closedBall.measurableSet)
    (indicator_nonneg (fun _ _ => weightedRadial_nonneg _ _ _ _)) ?_
  intro w
  by_cases hw : w ∈ Metric.closedBall v R
  · have hd : ‖v-w‖ ≤ R := by rwa [← dist_eq_norm,dist_comm,← Metric.mem_closedBall]
    have hv : v-w ∈ Metric.closedBall (0:Velocity) R := by
      rwa [Metric.mem_closedBall,dist_zero_right]
    rw [indicator_of_mem hw,singular,indicator_of_mem hv]
    exact (mul_le_of_le_one_left (radialFactor_nonneg γ (norm_nonneg _))
      (pairBell_le_one ha (v,w))).trans (radialFactor_small hγ.1.le (norm_nonneg _) hd)
  rw [indicator_of_notMem hw]
  exact mul_nonneg (rpow_nonneg hR.le _) (singular_nonneg _ _)

end FengWangKac.Boltzmann
