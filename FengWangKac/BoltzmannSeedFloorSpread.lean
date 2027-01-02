import FengWangKac.BoltzmannSeedFloorGain

/-! # Spreading from a ball of arbitrary radius and center -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

variable {X' : Spin}
def returnSize (R m ε : ℝ) := (π*4/3)*(ε/20*R)^3*(m^2/2)/(1+3*R)^3

theorem return_pos (hR : 0 < R) (hm : 0 < m) (he : 0 < ε) :
    0 < returnSize R m ε := by unfold returnSize; positivity

theorem return_point (hf : Background f L) (hγ : VerySoft γ)
    (hm : 0 ≤ m) (hp : ∀ z, ‖z-y‖ ≤ R → m ≤ f z) (hR : 0 < R)
    (he : 0 < ε) (he' : ε ≤ 1/32) (hv : ‖v-y‖ ≤ Spread.outer ε R)
    (hd : d ≤ m/4) (hs : s ∈ zone (ε/20)) (X' : Spin) :
    Spread.window γ (v-y) (ε/20*R) X' * (m^2/2) ≤ (1+3*R)^3 * retainedGain f v d s X' := by
  unfold Spread.window
  by_cases hx : spoke X' 0 ∈ closedBall (v-y) (ε/20*R)
  · rw [indicator_of_mem hx,mul_one]
    have hw : ‖partner (v-y) X'‖ ≤ ε/20*R := by
      rwa [mem_closedBall,dist_comm,dist_eq_norm] at hx
    have hy : |X'.1| ≤ 1+3*R := by
      rw [← spoke_norm X' 0,← sub_sub_cancel (v-y) (spoke X' 0)]
      refine (norm_sub_le _ _).trans ?_
      change ‖v-y‖ + ‖partner (v-y) X'‖ ≤ _
      linarith only [hv,outer_le hR.le he,hw,mul_le_mul_of_nonneg_right he' hR.le,hR.le]
    have hl : Spread.weight γ X' ≤ (1+3*R)^3 := by
      refine (Real.rpow_le_rpow (abs_nonneg _) hy (neg_nonneg.mpr hγ.nonpos)).trans ?_
      have hh := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+3*R by linarith)
        (show -γ ≤ ((3:ℕ):ℝ) by norm_num; linarith [hγ.1])
      rwa [Real.rpow_natCast] at hh
    obtain ⟨ha,hb⟩ := in_old_ball hR.le he he' hv hs hw
    have ha' : ‖v+kick s X'-y‖ ≤ R := by rwa [add_sub_right_comm]
    have hb' : ‖partner v X'-kick s X'-y‖ ≤ R := by
      rw [sub_right_comm,partner,sub_right_comm v]
      exact hb
    exact mul_le_mul hl (retained_lower hm hd (hp _ ha') (hp _ hb')) (by positivity) (by positivity)
  rw [indicator_of_notMem hx,mul_zero,zero_mul]
  exact mul_nonneg (by positivity) (retained_nonneg hf v d s X')

theorem return_gain (hf : Background f L) (hγ : VerySoft γ)
    (hm : 0 ≤ m) (hp : ∀ z, ‖z-y‖ ≤ R → m ≤ f z) (hR : 0 < R)
    (he : 0 < ε) (he' : ε ≤ 1/32) (hv : ‖v-y‖ ≤ Spread.outer ε R)
    (hd : 0 ≤ d) (hl : d ≤ m/4) :
    Gain γ f v d (ε/20) (returnSize R m ε) := by
  intro s hs
  have hq := (zone_angles (by linarith) hs).2
  obtain ⟨hi,hu⟩ := window_integral γ (v-y) (by positivity : 0 ≤ ε/20*R)
  have hj := retained_int hf hγ v hd hq
  have hh := integral_mono (hi.mul_const (m^2/2)) (hj.const_mul ((1+3*R)^3))
    (return_point hf hγ hm hp hR he he' hv hl hs)
  rw [integral_mul_const,hu,integral_const_mul] at hh
  exact (div_le_iff₀' (by positivity)).mpr hh

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
