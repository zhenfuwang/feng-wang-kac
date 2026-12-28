import FengWangKac.BoltzmannSpreadDilation

/-! # A compact gain estimate allowing an error at both outgoing velocities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem retained_lower (hm : 0 ≤ m) (hd : d ≤ m/4)
    (ha : m ≤ f (v + kick s X₀)) (hb : m ≤ f (partner v X₀ - kick s X₀)) :
    m^2/2 ≤ retainedGain f v d s X₀ := by
  rw [show m^2/2 = (m/2)*m by ring]
  exact mul_le_mul (le_max_of_le_left (by linarith)) hb hm
    (le_max_right _ _)

theorem seed_point (hf : Background f L) (hγ : VerySoft γ) (hm : 0 ≤ m)
    (hg : ∀ z, ‖z‖ ≤ 3 → 2*m ≤ g z) (hv : ‖v‖ ≤ 2) (hd : d ≤ m/4)
    (s : ℝ) (x : Spin) :
    window γ 0 1 x * (m^2/2) ≤ retainedGain f v d s x +
      m * (weight γ x * |f (v+kick s x)-g (v+kick s x)| +
        weight γ x * |f (partner v x-kick s x)-g (partner v x-kick s x)|) := by
  have hw := weight_nonneg γ x
  have hr := retained_nonneg hf v d s x
  unfold window
  by_cases hx : spoke x 0 ∈ Metric.closedBall (0 : Velocity) 1
  · rw [indicator_of_mem hx,mul_one]
    simp only [Metric.mem_closedBall,dist_zero_right,spoke_norm] at hx
    have hk : ‖v+kick s x‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [kick_norm]
      linarith [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (s/2)) (abs_nonneg x.1)]
    have hb : ‖partner v x-kick s x‖ ≤ 3 := by
      rw [partner_half]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,spoke_norm]
      linarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (s/2)) (abs_nonneg x.1)]
    by_cases ha : m ≤ f (v+kick s x) ∧ m ≤ f (partner v x-kick s x)
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (abs_nonneg _) hx (neg_nonneg.mpr hγ.nonpos))).trans
          (retained_lower hm hd ha.1 ha.2)
    have he : m ≤ |f (v+kick s x)-g (v+kick s x)| +
        |f (partner v x-kick s x)-g (partner v x-kick s x)| := by
      rcases not_and_or.mp ha with ha|ha
      · refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
        exact le_trans (by linarith [hg _ hk]) (neg_le_abs _)
      refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
      exact le_trans (by linarith [hg _ hb]) (neg_le_abs _)
    rw [← mul_add]
    refine le_add_of_nonneg_of_le hr ?_
    nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hm hw),
      mul_nonneg hw (sq_nonneg m)]
  rw [indicator_of_notMem hx,mul_zero,zero_mul]
  positivity

end Spread

end FengWangKac.Boltzmann
