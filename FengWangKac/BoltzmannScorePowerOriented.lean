import FengWangKac.BoltzmannScorePowerData

/-! # A scale-free pointwise bound for the full weighted score moment -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

def dataFactor (m T I : ℝ) := (π*4/3)*(1+32*T) + infoFactor m * I

theorem dataFactor_pos (hm : 0 < m) (hT : 0 < T) (hI : 0 ≤ I) :
    0 < dataFactor m T I := add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (infoFactor_pos hm).le hI)

theorem oriented (hf : LogSlice f c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hu : ν₀ ≤ 1) (hm : 0 < m) (hl : Floor f m)
    (hT : 0 < T)
    (hi : Integrable (Function.uncurry (diffusion (k+5) γ f x)) (Spatial.angular b))
    (hj : Integrable (Function.uncurry (received k ν₀ T f x)) region) :
    (π*4/3) * target k ν₀ f x ≤
      dissFactor k ν₀ T l m * hour (k+5) b γ f x +
      dataFactor m T (Fisher.information f) * data k f x +
      8 * rebate k T * aggregate k ν₀ T f x := by
  have ha := hb.exponent.1.le
  have hI := Weighted.information_nonnegative f
  have hx := bracket_pos x
  have hy := data_nn hf.density k x
  have hp := infoFactor_pos hm
  have hq := dissFactor_pos k ν₀ hT hb.lower_pos hm
  have hu' : 0 ≤ (π*4/3) * (1+32*T) := by positivity
  by_cases h : magnitude f x ≤ 32*T * bracket x
  · have h₁ := low hf.density ha hu (by positivity : 0 ≤ 32*T) h k
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (mul_nonneg hq.le (hour_nonneg _ hf.density _ _ _)) ?_)
      (mul_nonneg (mul_nonneg (by norm_num) (rebate_pos _ _).le)
        (aggregate_nn hf.density hT _ _ _))
    rw [dataFactor,add_mul,mul_assoc]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_nonneg (mul_nonneg hp.le hI) hy)
  have hz := (show 0 < 32*T*bracket x by positivity).trans (not_le.mp h)
  let r := T/magnitude f x
  have hr := div_pos hT hz
  have he : T = r*magnitude f x := (div_mul_cancel₀ T hz.ne').symm
  have hc : r * bracket x ≤ 1/32 := by
    unfold r
    rw [div_mul_eq_mul_div,div_le_iff₀ hz]
    linarith only [not_le.mp h]
  have hh := fee_oriented hf hb hγ hu hm hl hr hc hz he hi hj
  rw [rescale k ν₀ hr hz hb.lower_pos hm he] at hh
  refine hh.trans (add_le_add_right (add_le_add_left ?_ _) _)
  rw [dataFactor,add_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg hu' hy)
    (mul_le_mul_of_nonneg_left (lower_order hf.density ha hu k x) (mul_nonneg hp.le hI))

theorem choose_scale (k : ℕ) :
    ∃ T > (0:ℝ), 8 * rebate k T * size ≤ (π*4/3)/2 := by
  have he : Tendsto (fun t : ℝ => 8 * ((2:ℝ)^k*32*exp (-t)) * size)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((2:ℝ)^k*32)).const_mul 8).mul_const size)
  obtain ⟨t,ht,h⟩ := ((eventually_gt_atTop 0).and
    (he.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (π*4/3)/2)))).exists
  refine ⟨32*t,by positivity,?_⟩
  rw [rebate,mul_div_cancel_left₀ t (by norm_num : (32:ℝ) ≠ 0)]
  exact h.le

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
