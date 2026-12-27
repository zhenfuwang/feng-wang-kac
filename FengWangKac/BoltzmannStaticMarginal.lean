import FengWangKac.BoltzmannStaticOtherHit

/-! # The marginal correction to production is negligible for the two-hit tilt -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

theorem weight_recovery (hh : MeasurableSet H) (hf : PositiveDensity f)
    (hg : GaussianDatum f C a) (n : ℕ) :
    1-exp (-2*(n:ℝ)) ≤ mass (tailLevel C a) H f n := by
  refine (hg.retained_bound n).1.trans (integral_mono
    ((tensorDensity_integrable hf.integrable).indicator (lowEnergy_sector _ _).measurable)
    (weight_int hh hf _ _) ?_)
  intro V
  by_cases hv : V ∈ lowEnergy (tailLevel C a) n
  · simp only [weight,indicator_of_mem hv]
    exact le_mul_of_one_le_left (tensorDensity_pos hf.pos V).le (boost_bounds H V).1
  simp [weight,hv]

def error (n : ℕ) (d : ℝ) := exp (-2*(n:ℝ)) + n*d

theorem error_nonneg (n : ℕ) (hd : 0 ≤ d) : 0 ≤ error n d := by unfold error; positivity

theorem TiltLaw.marginal (h : TiltLaw (tailLevel C a) H f n)
    (hh : MeasurableSet H) (hf : PositiveDensity f) (hg : GaussianDatum f C a)
    (hw : W.pair.Bounded L) (k : Fin n) :
    mass (tailLevel C a) H f n *
      marginalMean (density (tailLevel C a) H f) k (projection W f) ≤
      L * error n ((velocityLaw f).real H) := by
  haveI := velocityLaw_prob hf
  let K := tailLevel C a
  let Z := mass K H f n
  let F := (density K H f : Configuration n → ℝ)
  have hi := (h.finite hw k).first
  have hj := h.entropy.integrable_left.mul_const L
  have ht := (two_gain hh k K (shifted_projection hw hf)
    (fun v => neg_le_iff_add_nonneg.mp (projection_floor hw hf v)) hw.nonneg).le
  rw [base_integral hf] at ht
  have he (V : Configuration n) :
      weight K H V * (projection W f (V k) + L) * tensorDensity f V =
        Z * (F V * projection W f (V k) + F V * L) := by
    have hz : Z*F V = weight K H V * tensorDensity f V := by
      change Z*(Z⁻¹ * _) = _
      exact mul_inv_cancel_left₀ h.pos.ne' _
    linear_combination -(projection W f (V k) + L) * hz
  simp only [he,integral_const_mul] at ht
  change Integrable (fun V => F V * projection W f (V k)) at hi
  change Integrable (fun V => F V * L) at hj
  have hm : (∫ V, F V) = 1 := h.entropy.mass
  rw [integral_add hi hj,integral_mul_const,hm,one_mul] at ht
  have hs : 1-exp (-2*(n:ℝ)) ≤ Z := weight_recovery hh hf hg n
  change Z * (∫ V, F V * projection W f (V k)) ≤ _
  unfold error
  linarith only [ht,mul_le_mul_of_nonneg_left hs hw.nonneg]

end Packets.Static

end FengWangKac.Boltzmann
