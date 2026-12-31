import FengWangKac.BoltzmannHSUajThreshold

/-! # From velocity L¹ convergence and a higher bound to Lᵖ convergence -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

abbrev Spatial (p : ℝ) := Lp ℝ (ENNReal.ofReal p) (volume : Measure Velocity)

def point (p : ℝ) (f : Velocity → ℝ) : Spatial p := by
  classical
  exact if hi : MemLp f (ENNReal.ofReal p) volume then hi.toLp f else 0

theorem ae_point (h : MemLp f (ENNReal.ofReal p)) :
    ⇑(point p f) =ᵐ[volume] f := by
  classical
  rw [point,dif_pos h]
  exact h.coeFn_toLp

theorem dist_point (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p)) (hg : MemLp g (ENNReal.ofReal p)) :
    dist (point p f) (point p g) = (∫ v, |f v - g v|^p) ^ p⁻¹ := by
  have hi := Lp.memLp (point p f - point p g)
  rw [Lp.dist_eq_norm,Lp.norm_def,hi.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (point p f) (point p g),ae_point hf,ae_point hg]
    with v h h₁ h₂
  rw [h,Pi.sub_apply,h₁,h₂,Real.norm_eq_abs]

theorem upgrade_integral {l : Filter ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (hg : Integrable g) (hj : Expected volume (fun v => |g v| ^ q) K)
    (h : ∀ᶠ r in l, Integrable (u r) ∧ Expected volume (fun v => |u r v| ^ q) K)
    (hd : Tendsto (fun r => velocityL1 (u r) g) l (𝓝 0)) :
    Tendsto (fun r => ∫ v, |u r v - g v| ^ p) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun r =>
    ha.trans_le (integral_nonneg fun v => by positivity),fun ε hε => ?_⟩
  have h₀ : Tendsto (fun R : ℝ => R^(p-q)*2^q*(K+K)) atTop (𝓝 0) := by
    rw [show p-q = -(q-p) by ring]
    simpa only [zero_mul] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).mul_const ((2:ℝ)^q)).mul_const (K+K)
  obtain ⟨R,hR,h₁⟩ := ((eventually_gt_atTop 0).and (h₀.eventually (gt_mem_nhds hε))).exists
  have h₂ : Tendsto (fun r => R^(p-1)*velocityL1 (u r) g + R^(p-q)*2^q*(K+K))
      l (𝓝 (R^(p-q)*2^q*(K+K))) := by
    simpa only [mul_zero,zero_add] using
      (hd.const_mul (R^(p-1))).add_const (R^(p-q)*2^q*(K+K))
  filter_upwards [h₂.eventually (gt_mem_nhds h₁),h] with r hr h'
  exact (below_bound hp hpq hR h'.1 hg h'.2 hj).le.trans_lt hr

theorem upgrade {l : Filter ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (hpq : p < q)
    (hg : Integrable g) (hj : Expected volume (fun v => |g v| ^ q) K)
    (h : ∀ᶠ r in l, Integrable (u r) ∧ Expected volume (fun v => |u r v| ^ q) K)
    (hd : Tendsto (fun r => velocityL1 (u r) g) l (𝓝 0)) :
    Tendsto (fun r => point p (u r)) l (𝓝 (point p g)) := by
  have hp' : 0 < p := by linarith
  have ht := ((Real.continuousAt_rpow_const 0 p⁻¹
    (Or.inr (inv_nonneg.mpr hp'.le))).tendsto).comp (upgrade_integral hp hpq hg hj h hd)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.zero_rpow (inv_pos.mpr hp').ne',Function.comp_def] at ht
  refine ht.congr' ?_
  filter_upwards [h] with r hr
  exact (dist_point hp' (lp_class hp hpq.le hr.1 hr.2.integrable)
    (lp_class hp hpq.le hg hj.integrable)).symm

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
