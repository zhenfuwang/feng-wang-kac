import FengWangKac.BoltzmannHSUgOrder
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # A joint time and velocity Fréchet differential -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
def gradient (u u' : ℝ → Velocity → ℝ) (s : ℝ) (v : Velocity) : ℝ × Velocity →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Velocity).smulRight (u' s v) +
    (fderiv ℝ (u s) v).comp (ContinuousLinearMap.snd ℝ ℝ Velocity)

theorem joint_error (hs : Shape 0 2 M (u s))
    (hl : Shape 0 1 (L * |t-s|) (u t-u s))
    (hr : Shape 0 0 (R * |t-s|^2) (remainder u u' s t))
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (ha : |t-s| ≤ δ) (hb : ‖w-v‖ ≤ δ) (hc : δ ≤ 1) :
    |u t w-u s v-gradient u u' s v (t-s,w-v)| ≤ (2*M+L+R)*δ^2 := by
  have hi := hs.error (hb.trans hc) v
  have hj := (hl.step (hb.trans hc)).size.bound v
  have hk := hr.size.bound v
  rw [inc,add_sub_cancel] at hi
  rw [inc,add_sub_cancel,Pi.sub_apply,Pi.sub_apply] at hj
  simp only [remainder,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hk
  have hδ := (abs_nonneg _).trans ha
  have he : 2*M*‖w-v‖^2 + L * |t-s| * ‖w-v‖ + R * |t-s|^2 ≤ (2*M+L+R)*δ^2 := by
    rw [add_mul,add_mul,sq δ]
    rw [sq,sq,mul_assoc L]
    gcongr
  refine le_trans ?_ he
  change |u t w-u s v-((t-s)*u' s v + fderiv ℝ (u s) v (w-v))| ≤ _
  rw [abs_le] at hi hj hk ⊢
  constructor <;> linarith only [hi,hj,hk]

theorem Evolves.joint (h : Evolves I u u') (hi : Convex ℝ I)
    (hu : Stable I u) (hv : Stable I u') (hs : s ∈ I) (v : Velocity) :
    HasFDerivWithinAt (Function.uncurry u) (gradient u u' s v)
      (I ×ˢ (univ : Set Velocity)) (s,v) := by
  obtain ⟨M,hM,hm⟩ := hu.estimates 0 2
  obtain ⟨L,hL,hl⟩ := hu.variation 0 1
  obtain ⟨R,hR,hr⟩ := h.taylor hi hv.variation 0 0
  rw [HasFDerivWithinAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hp : 0 < 2*M+L+R+1 := by positivity
  have hh := Metric.ball_mem_nhds (s,v) (show 0 < min 1 (ε/(2*M+L+R+1)) by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh] with z hz hz'
  rw [Metric.mem_ball,dist_eq_norm,lt_min_iff,lt_div_iff₀ hp] at hz'
  have ha : |z.1-s| ≤ ‖z-(s,v)‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (z-(s,v))
  have hb : ‖z.2-v‖ ≤ ‖z-(s,v)‖ := norm_snd_le (z-(s,v))
  have he : (2*M+L+R)*‖z-(s,v)‖ ≤ ε := by
    linarith only [hz'.2,norm_nonneg (z-(s,v))]
  rw [Real.norm_eq_abs]
  exact (joint_error (hm s hs) (hl s hs z.1 hz.1) (hr s hs z.1 hz.1)
    hM hL hR ha hb hz'.1.le).trans (by
    rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _))

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
