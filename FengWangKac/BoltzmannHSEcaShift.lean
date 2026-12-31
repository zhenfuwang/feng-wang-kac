import FengWangKac.BoltzmannHSEcaAngle

/-! # A local shift estimate for the normalized velocity probe -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
def measureCost := (π*4/3)*2^3

theorem measureCost_pos : 0 < measureCost := by unfold measureCost; positivity

theorem sample_holder (hf : Stock f ν₀ X B P M δ) (hp : Probe r ψ)
    (hr : 2*r ≤ 1) (hx : ‖x‖ ≤ X) (hz : ‖z‖ ≤ 1) :
    |sample ψ f (x-z)-sample ψ f x| ≤ measureCost * M * r^3 * ‖z‖^δ := by
  have ht := hp.radius
  let F := fun v => ψ (v-(x-z))*f v
  have hi : Integrable F := hp.int hf.basic (x-z)
  have hj := hi.comp_sub_right z
  have hk := hp.int hf.basic x
  let E := closedBall x (2*r)
  have hm : IntegrableOn (fun _ => M*‖z‖^δ) E :=
    integrableOn_const measure_closedBall_lt_top.ne
  change |(∫ v, F v)-_| ≤ _
  rw [← integral_sub_right_eq_self F z,sample,← integral_sub hj hk]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hj.sub hk).abs (hm.integrable_indicator measurableSet_closedBall)
      ?_).trans_eq ?_)
  · have hg := hf.good (by simpa using hz : ‖-z‖ ≤ 1) (le_refl ‖-z‖)
    filter_upwards [hg] with v hv
    dsimp only [Pi.sub_apply,F]
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul]
    by_cases hw : v ∈ E
    · rw [indicator_of_mem hw]
      rw [show E = closedBall x (2*r) from rfl,mem_closedBall,dist_eq_norm] at hw
      have he := (hv (by linarith [norm_sub_norm_le v x])).2.2
      rw [increment,norm_neg,← sub_eq_add_neg,abs_sub_comm] at he
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp.bound _)).trans he
    rw [indicator_of_notMem hw]
    rw [show E = closedBall x (2*r) from rfl,mem_closedBall,dist_eq_norm] at hw
    rw [hp.zero _ (le_of_not_ge hw),abs_zero,zero_mul]
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    volume_velocity_ball _ (by positivity : 0 ≤ 2*r),measureCost]
  ring

theorem step_holder (hf : Stock f ν₀ X B P M δ) (hp : Probe r ψ)
    (hs : Separation K A L r) (hx : ‖x‖ ≤ X) (hd : 0 < ‖x-w‖)
    (hθ : bend (incoming (x,w)) σ ≤ A*r/‖x-w‖) :
    |step X ψ f x w σ| ≤ measureCost * M * r^3 * ‖x-w‖^δ * (bend (incoming (x,w)) σ)^δ := by
  have hr := hp.radius
  have hs' : ‖shift (x,w) σ‖ ≤ ‖x-w‖/2 * bend (incoming (x,w)) σ := bend_shift _ _
  have hu := hs'.trans (mul_le_mul_of_nonneg_right (half_le_self hd.le) (bend_nn _ _))
  have hv := hu.trans ((le_div_iff₀' hd).mp hθ)
  have ht : ‖shift (x,w) σ‖ ≤ 1 := by linarith [hs.frozen,hs.unit]
  have hh := sample_holder hf hp (by linarith [hs.short,hs.unit]) hx ht
  have hm := hf.nn
  have hc := measureCost_pos
  rw [step,abs_mul,abs_of_nonneg (gate_nn _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _)).trans (hh.trans ?_)
  rw [mul_assoc _ (‖x-w‖^δ),← Real.mul_rpow hd.le (bend_nn _ _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hu hf.order.1.le)
    (by positivity)

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
