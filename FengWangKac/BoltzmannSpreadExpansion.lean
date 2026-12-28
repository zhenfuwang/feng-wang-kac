import FengWangKac.BoltzmannSpreadSeed

/-! # Geometry of the two inputs in a nearly right-angle collision -/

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

def outer (ε R : ℝ) := √2 * (1-ε) * R

theorem right_angle (hη : 0 ≤ η) (he : η ≤ 1/4) (hs : s ∈ zone η) :
    √2 * |cos (s/2)| ≤ 1+η ∧ √2 * |sin (s/2)| ≤ 1+η := by
  have hc := (zone_angles he hs).2.cos_nonneg
  have ht : cos s ≤ η := by
    rw [← Real.sin_pi_div_two_sub]
    exact (Real.sin_le (sub_nonneg.mpr hs.2)).trans (by linarith only [hs.1])
  have hw := Real.cos_two_mul (s/2)
  rw [mul_div_cancel₀ s (by norm_num : (2:ℝ) ≠ 0)] at hw
  have hi := Real.sin_sq_add_cos_sq (s/2)
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by norm_num),sq_abs]
    linarith only [hw,ht,hη,sq_nonneg η]
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by norm_num),sq_abs]
  linarith only [hw,hc,hi,hη,sq_nonneg η]

theorem input_radius (hR : 0 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/32)
    (hv : ‖v‖ ≤ outer ε R) (hw : ‖w‖ ≤ ε/20*R)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : √2*c ≤ 1+ε/20)
    (hz : ‖z-w‖ ≤ c * ‖v-w‖) : ‖z‖ ≤ R := by
  have hr : 0 ≤ (1-ε)*R := mul_nonneg (by linarith) hR
  calc
    ‖z‖ ≤ ‖z-w‖ + ‖w‖ := by simpa using norm_add_le (z-w) w
    _ ≤ c * (‖v‖ + ‖w‖) + ‖w‖ :=
      add_le_add_right (hz.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc)) _
    _ ≤ c * outer ε R + 2 * (ε/20*R) := by
      rw [mul_add]
      linarith only [hw,mul_le_mul_of_nonneg_left hv hc,
        mul_le_of_le_one_left (norm_nonneg w) hc']
    _ ≤ R := by
      unfold outer
      linarith only [mul_le_mul_of_nonneg_right hx hr,
        mul_nonneg he.le hR,mul_nonneg (sq_nonneg ε) hR]

theorem in_old_ball (hR : 0 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/32)
    (hv : ‖v‖ ≤ outer ε R) (hs : s ∈ zone (ε/20))
    (hw : ‖partner v X₀‖ ≤ ε/20*R) :
    ‖v+kick s X₀‖ ≤ R ∧ ‖partner v X₀-kick s X₀‖ ≤ R := by
  obtain ⟨hc,ht⟩ := right_angle (by positivity) (by linarith) hs
  have hr : ‖v-partner v X₀‖ = |X₀.1| := by rw [partner,sub_sub_cancel,spoke_norm]
  constructor
  · refine input_radius hR he he' hv hw (abs_nonneg _) (Real.abs_cos_le_one _) hc ?_
    rw [hr,show v + kick s X₀ - partner v X₀ = v - (partner v X₀ - kick s X₀) by abel,
      partner_half,sub_sub_cancel,norm_smul,Real.norm_eq_abs,spoke_norm]
  refine input_radius hR he he' hv hw (abs_nonneg _) (Real.abs_sin_le_one _) ht ?_
  rw [hr,sub_right_comm,sub_self,zero_sub,norm_neg,kick_norm]

end Spread

end FengWangKac.Boltzmann
