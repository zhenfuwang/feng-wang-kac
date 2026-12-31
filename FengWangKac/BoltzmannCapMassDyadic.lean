import FengWangKac.BoltzmannCapMassBand
import FengWangKac.BoltzmannHSUfDyadic

/-! # A summable bound for arbitrarily small relative speeds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

open Appendix.ClassicalUpgrade.HigherOrder

def shellCost (γ G : ℝ) := (1/8:ℝ)^(γ+1) * G * 786432^2

theorem band_scale (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hx : AtPeak f r x)
    (hr : 0 < r) (ht : t ∈ Ioc (0:ℝ) 1) :
    |drift b γ f x r (slow (t*r/4)) - drift b γ f x r (slow (t/2*r/4))| ≤
      shellCost γ G*r^γ*sample (cap r) f x ^ 2 * t^(γ+3) := by
  have ht' := ht.1
  have hd : 0 < t*r/4 := by positivity
  have hG := zero_lt_one.trans_le hb.size
  rw [show t/2*r/4 = t*r/4/2 by ring,difference_eq hi hd]
  have hh := shell_mass hf hr hx (mul_pos (by norm_num : (0:ℝ)<2) hd)
    (by linarith only [mul_le_mul_of_nonneg_right ht.2 hr.le])
  refine (band_bound hi hf hb hγ hr hd).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg hf.nonneg) hh 2) (by positivity)).trans_eq ?_)
  rw [shellCost,show t*r/4/2 = 1/8*t*r by ring,
    Real.mul_rpow (by positivity) hr.le,Real.mul_rpow (by positivity) ht'.le,
    show γ+3 = (γ+1)+2 by ring,Real.rpow_add ht' (γ+1) 2,Real.rpow_two,Real.rpow_add_one hr.ne']
  field_simp
  ring

theorem drift_zero (hi : Integrable (test f x r) (full b γ).law) :
    Tendsto (fun t : ℝ => drift b γ f x r (slow (t*r/4))) (𝓝[>] 0) (𝓝 0) := by
  let H := tested b γ (cap r) f x
  have hh := secondary_int hi
  have hl : Tendsto (fun t : ℝ => t*r/4) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h₀.mul_const r).div_const (4:ℝ)
  simp only [drift,← integral_indicator (slow_meas _)]
  conv_rhs => rw [← integral_zero Pair ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖H p‖)
    (Eventually.of_forall fun t => (hh.indicator (slow_meas (t*r/4))).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun p => ?_) hh.norm
    (ae_of_all _ fun p => ?_)
  · exact norm_indicator_le_norm_self _ _
  apply tendsto_const_nhds.congr'
  rcases (speed_nonneg p).eq_or_lt with hp|hp
  · have he : H p = 0 := by
      have h : p.1 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp hp.symm)
      simp [H,tested,effect,LocalMass.action,LocalMass.swing,move,LocalMass.gain,unchanged h]
    filter_upwards with t
    by_cases h : p ∈ slow (t*r/4) <;> simp [h,show tested b γ (cap r) f x p = 0 from he]
  filter_upwards [hl.eventually (gt_mem_nhds hp)] with t ht
  exact (indicator_of_notMem (show p ∉ slow (t*r/4) from not_le.mpr ht) H).symm

def slowCost (γ G : ℝ) := series (shellCost γ G) (γ+3)

theorem slow_bound (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hx : AtPeak f r x)
    (hr : 0 < r) :
    |drift b γ f x r (slow (r/4))| ≤ slowCost γ G*r^γ*sample (cap r) f x ^ 2 := by
  have ht := Appendix.ClassicalUpgrade.HigherOrder.recover (right_mem_Ioc.mpr zero_lt_one) (show 0 < γ+3 by linarith [hγ.1])
    (drift_zero hi) (fun _ hp => band_scale hi hf hb hγ hx hr hp)
  rw [one_mul,sub_zero,Real.one_rpow,mul_one] at ht
  exact ht.trans_eq (by unfold slowCost series; ring)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
