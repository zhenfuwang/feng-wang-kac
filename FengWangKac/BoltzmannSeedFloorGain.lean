import FengWangKac.BoltzmannSeedFloorDeficit

/-! # Generating a lower collision gain in a small ball with arbitrary center -/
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

theorem gain_point (hf : Background f L) (hγ : VerySoft γ) (hm : 0 ≤ m)
    (hr : r ≤ 1) (hv : ‖v-y‖ ≤ 2*r) (hd : d ≤ m/4)
    (s : ℝ) (X' : Spin) :
    Spread.window γ 0 r X' * (m^2/2) ≤ retainedGain f v d s X' +
      m * (Spread.weight γ X' * deficit f y r m (v+kick s X') +
        Spread.weight γ X' * deficit f y r m (partner v X'-kick s X')) := by
  have hw := Spread.weight_nonneg γ X'
  have h₀ := deficit_nn f y (v+kick s X') r m
  have h₁ := deficit_nn f y (partner v X'-kick s X') r m
  have hn := retained_nonneg hf v d s X'
  unfold Spread.window
  by_cases hx : spoke X' 0 ∈ closedBall (0 : Velocity) r
  · rw [indicator_of_mem hx,mul_one]
    simp only [mem_closedBall,dist_zero_right,spoke_norm] at hx
    have hk : v+kick s X' ∈ closedBall y (3*r) := by
      rw [mem_closedBall,dist_eq_norm,add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [kick_norm]
      linarith [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (s/2)) (abs_nonneg X'.1)]
    have hb : partner v X'-kick s X' ∈ closedBall y (3*r) := by
      rw [mem_closedBall,dist_eq_norm,partner_half,sub_right_comm]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,spoke_norm]
      linarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (s/2)) (abs_nonneg X'.1)]
    by_cases ha : m ≤ f (v+kick s X') ∧ m ≤ f (partner v X'-kick s X')
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (abs_nonneg _) (hx.trans hr) (neg_nonneg.mpr hγ.nonpos))).trans
          (retained_lower hm hd ha.1 ha.2)
    have he : m ≤ deficit f y r m (v+kick s X') + deficit f y r m (partner v X'-kick s X') := by
      rcases not_and_or.mp ha with ha|ha
      · refine le_add_of_le_of_nonneg ?_ h₁
        rw [deficit,indicator_of_mem hk]
        exact le_max_of_le_left (by linarith)
      refine le_add_of_nonneg_of_le h₀ ?_
      rw [deficit,indicator_of_mem hb]
      exact le_max_of_le_left (by linarith)
    rw [← mul_add]
    refine le_add_of_nonneg_of_le hn ?_
    nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hm hw),
      mul_nonneg hw (sq_nonneg m)]
  rw [indicator_of_notMem hx,mul_zero,zero_mul]
  positivity

theorem gain (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hm : 0 < m) (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : ‖v-y‖ ≤ 2*r) (hd : 0 ≤ d) (hl : d ≤ m/4)
    (he : (∫ v, deficit f y r m v) ≤ π*m/48*r^3) :
    Gain γ f v d (1/4) (π*m^2/3*r^3) := by
  intro s hs
  obtain ⟨hs₀,hs₁⟩ := zone_angles le_rfl hs
  have hg := SharpCooling.density hf
  obtain ⟨h₁,h₂⟩ := post_input γ v hs₁ hs₀
    (deficit_meas hg y r m) (deficit_int hg y r m) (fun v => deficit_nn f y v r m)
  have ha := h₁.add h₂
  obtain ⟨hw,hw'⟩ := window_integral γ 0 hr.1.le
  have hi := retained_int (Spread.background hf) hγ v hd hs₁
  have hn := integral_mono (hw.mul_const (m^2/2)) (hi.add (ha.integrable.const_mul m))
    (gain_point (Spread.background hf) hγ hm.le hr.2 hv hl s)
  simp only [Pi.add_apply] at hn
  rw [integral_mul_const,hw',integral_add hi (ha.integrable.const_mul _),integral_const_mul] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left ha.le hm.le,mul_le_mul_of_nonneg_left he hm.le]

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
