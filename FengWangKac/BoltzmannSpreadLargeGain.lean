import FengWangKac.BoltzmannSpreadExpansion

/-! # Gain from the small partner ball, uniformly in the expanding radius -/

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

theorem outer_le (hR : 0 ≤ R) (he : 0 < ε) : outer ε R ≤ 2*R := by
  have hr : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (sub_le_self _ he.le)).trans hr) hR

theorem large_point (hf : Background f L) (hγ : VerySoft γ)
    (hm : 0 ≤ m) (hp : ∀ z, ‖z‖ ≤ R → m ≤ f z) (hR : 1 ≤ R)
    (he : 0 < ε) (he' : ε ≤ 1/32) (hv : ‖v‖ ≤ outer ε R) (hd : d ≤ m/4)
    (hs : s ∈ zone (ε/20)) (x : Spin) :
    window γ v (ε/20*R) x * (m^2/2) ≤ (3*R)^3 * retainedGain f v d s x := by
  have hR' : 0 < R := by linarith
  unfold window
  by_cases hx : spoke x 0 ∈ Metric.closedBall v (ε/20*R)
  · rw [indicator_of_mem hx,mul_one]
    have hw : ‖partner v x‖ ≤ ε/20*R := by
      rwa [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hx
    have hy : |x.1| ≤ 3*R := by
      rw [← spoke_norm x 0,← sub_sub_cancel v (spoke x 0)]
      refine (norm_sub_le _ _).trans ?_
      change ‖v‖ + ‖partner v x‖ ≤ _
      linarith only [hv,outer_le hR'.le he,hw,mul_le_mul_of_nonneg_right he' hR'.le,hR'.le]
    have hl : weight γ x ≤ (3*R)^3 := by
      refine (Real.rpow_le_rpow (abs_nonneg _) hy (neg_nonneg.mpr hγ.nonpos)).trans ?_
      have hh := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 3*R by linarith)
        (show -γ ≤ ((3:ℕ):ℝ) by norm_num; linarith [hγ.1])
      rwa [Real.rpow_natCast] at hh
    obtain ⟨ha,hb⟩ := in_old_ball hR'.le he he' hv hs hw
    exact mul_le_mul hl (retained_lower hm hd (hp _ ha) (hp _ hb)) (by positivity) (by positivity)
  rw [indicator_of_notMem hx,mul_zero,zero_mul]
  exact mul_nonneg (by positivity) (retained_nonneg hf v d s x)

def boost : ℝ := (π*4/3)/(2*20^3*3^3)

theorem boost_pos : 0 < boost := by unfold boost; positivity

theorem large_gain (hf : Background f L) (hγ : VerySoft γ)
    (hm : 0 ≤ m) (hp : ∀ z, ‖z‖ ≤ R → m ≤ f z) (hR : 1 ≤ R)
    (he : 0 < ε) (he' : ε ≤ 1/32) (hv : ‖v‖ ≤ outer ε R)
    (hd : 0 ≤ d) (hl : d ≤ m/4) :
    Gain γ f v d (ε/20) (boost*m^2*ε^3) := by
  intro s hs
  have hR' : 0 < R := by linarith
  have hq := (zone_angles (by linarith) hs).2
  obtain ⟨hi,hu⟩ := window_integral γ v (by positivity : 0 ≤ ε/20*R)
  have hj := retained_int hf hγ v hd hq
  have hh := integral_mono (hi.mul_const (m^2/2)) (hj.const_mul ((3*R)^3))
    (large_point hf hγ hm hp hR he he' hv hl hs)
  rw [integral_mul_const,hu,integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3*R)^3)
  unfold boost
  exact le_trans (le_of_eq (by ring)) hh

end Spread

end FengWangKac.Boltzmann
