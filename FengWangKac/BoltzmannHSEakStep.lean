import FengWangKac.BoltzmannHSEajPrice

/-! # First variation under the frozen displacement -/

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

def step (X : ℝ) (ψ f : Velocity → ℝ) (x w : Velocity) (σ : Direction) :=
  gate X x * (sample ψ f (x-shift (x,w) σ) - sample ψ f x)

theorem step_meas (hp : Probe r ψ) (hf : Density f) (X : ℝ) (x : Velocity) :
    Measurable (Function.uncurry (step X ψ f x)) := by
  have hi := measurable_incoming.comp
    (show Measurable (fun p : Velocity × Direction => (x,p.1)) from
      measurable_const.prodMk measurable_fst)
  have hs := continuous_speed.measurable.comp
    (show Measurable (fun p : Velocity × Direction => (x,p.1)) from
      measurable_const.prodMk measurable_fst)
  have hm : Measurable (fun p : Velocity × Direction => shift (x,p.1) p.2) :=
    (hs.div_const 2).smul ((measurable_subtype_coe.comp measurable_snd).sub
      (measurable_subtype_coe.comp hi))
  exact measurable_const.mul (((hp.sample_cont hf).measurable.comp
    (measurable_const.sub hm)).sub measurable_const)

theorem step_abs (hp : Probe r ψ) (hf : Density f) (X : ℝ) (x w : Velocity)
    (σ : Direction) : |step X ψ f x w σ| ≤ 2 := by
  have hy (y : Velocity) : |sample ψ f y| ≤ 1 :=
    (hp.le hf y).trans ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq
      hf.mass)
  rw [step,abs_mul,abs_of_nonneg (gate_nn _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _)).trans
    ((abs_sub _ _).trans ((add_le_add (hy _) (hy _)).trans_eq (by norm_num)))

theorem step_linear (hp : Probe r ψ) (hf : Density f) (X : ℝ) (x w : Velocity)
    (σ : Direction) :
    |step X ψ f x w σ| ≤ ‖x-w‖/r*bend (incoming (x,w)) σ := by
  rw [step,abs_mul,abs_of_nonneg (gate_nn _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _)).trans
    ((hp.sample_shift hf _ _).trans ?_)
  rw [norm_sub_rev,sub_sub_cancel,div_mul_eq_mul_div]
  have hh : ‖shift (x,w) σ‖ ≤ ‖x-w‖/2 * bend (incoming (x,w)) σ := bend_shift _ _
  exact div_le_div_of_nonneg_right (by linarith) hp.radius.le

theorem step_short (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f)
    (X : ℝ) (x w : Velocity) (hs : 0 < s) :
    Integrable (fun σ => brief b (incoming (x,w)) s σ * step X ψ f x w σ) surface := by
  have hr := hp.radius
  have hm : Measurable (step X ψ f x w) := by
    have hh := (step_meas hp hf X x).comp
      (show Measurable (fun σ : Direction => (w,σ)) from measurable_const.prodMk measurable_id)
    simp only [Function.comp_def,Function.uncurry] at hh
    exact hh
  have hi := (hb.short (incoming (x,w)) hs).integrable.const_mul (‖x-w‖/r)
  refine hi.mono' ((brief_meas b _ s).mul hm).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (brief_nn _ _ _ _),mul_left_comm (‖x-w‖/r)]
  exact mul_le_mul_of_nonneg_left (step_linear hp hf X x w σ) (brief_nn _ _ _ _)

theorem fixed_formula (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f)
    (γ X : ℝ) (x w : Velocity) (hs : 0 < s) :
    fixedRate b γ s X ψ f x w = ‖x-w‖^γ *
      (∫ σ, brief b (incoming (x,w)) s σ * step X ψ f x w σ ∂surface) := by
  have h₀ : (fun v => f v * (∫ σ, still b γ s ψ x w v σ ∂surface)) =
      fun v => ∫ σ, f v * still b γ s ψ x w v σ ∂surface :=
    funext fun v => (integral_const_mul _ _).symm
  unfold fixedRate
  rw [h₀,integral_integral_swap (still_joint hb hp hf hs γ x w),← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  have hj : (fun v => f v * still b γ s ψ x w v σ) =
      fun v => (brief b (incoming (x,w)) s σ * ‖x-w‖^γ) *
        (f v * kick ψ x v (shift (x,w) σ)) := by
    funext v
    unfold still frozen
    ring
  rw [hj,integral_const_mul,kick_integral hp hf,step]
  ring

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
