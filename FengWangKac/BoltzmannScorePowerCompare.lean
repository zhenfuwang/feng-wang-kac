import FengWangKac.BoltzmannScorePowerTranslate

/-! # Comparing the score at the two ends of a short arc -/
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

theorem bracket_local (hle : ‖h‖ ≤ 1) (x : Velocity) :
    bracket x ≤ 2 * bracket (x+h) := by
  have hs := bracket_le_dist_add x (x+h)
  rw [show x-(x+h) = -h by abel,norm_neg] at hs
  linarith only [hs,hle,bracket_ge_one (x+h)]

theorem twice (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hle : X ≤ 2*Y) : X^ν₀ ≤ 2*Y^ν₀ := by
  refine (Real.rpow_le_rpow hx hle hn).trans ?_
  rw [Real.mul_rpow (by norm_num) hy]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) hu) (by positivity)

theorem compare_target (hf : PositiveDensity f) (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1)
    (hw : bracket x ≤ 2 * bracket y) (hz : magnitude f x ≤ 2 * magnitude f y)
    (h : f x ≤ exp (-(T/32))*f y) (k : ℕ) :
    target k ν₀ f x ≤ 2^k * 8 * exp (-(T/32)) * target k ν₀ f y := by
  have hx := bracket_pos x
  have hy := bracket_pos y
  have hp := hf.pos x
  have hq := hf.pos y
  have hx' : 0 ≤ magnitude f x := norm_nonneg _
  have hy' : 0 ≤ magnitude f y := norm_nonneg _
  unfold target
  refine (mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx.le hw k) h
    hp.le (by positivity)) (pow_le_pow_left₀ hx' hz 2) (by positivity) (by positivity))
    (twice hn hu hx' hy' hz) (by positivity) (by positivity)).trans ?_
  rw [mul_pow, mul_pow]
  exact le_of_eq (by ring)

def rebate (k : ℕ) (T : ℝ) := (2:ℝ)^k * 32 * exp (-(T/32))

theorem rebate_pos (k : ℕ) (T : ℝ) : 0 < rebate k T := by unfold rebate; positivity

theorem compare (hf : PositiveDensity f) (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1)
    (hJ : ‖partner x J‖ ≤ 4) (hr : 0 < r) (hs : s ∈ Ioc (r/2) r)
    (hc : r * bracket x ≤ 1/32) (hz : 0 < magnitude f x)
    (he : T = r * magnitude f x)
    (hy : magnitude f x ≤ 2 * magnitude f (x+kick s J))
    (hy' : magnitude f (x+kick s J) ≤ 2 * magnitude f x)
    (h : f x ≤ exp (-(T/32)) * f (x+kick s J)) (k : ℕ) :
    target k ν₀ f x ≤ r * rebate k T * received k ν₀ T f x s J := by
  have hs' := (half_pos hr).trans hs.1
  have hk := displacement hJ hs'.le ((mul_le_mul_of_nonneg_right hs.2 (bracket_pos x).le).trans hc)
  have hp : ‖partner (x+kick s J) J‖ ≤ 5 := by
    rw [show partner (x+kick s J) J = partner x J + kick s J by unfold partner; abel]
    exact (norm_add_le _ _).trans (by linarith only [hJ,hk])
  let y := x+kick s J
  have hpos : 0 < magnitude f y := by change 0 < magnitude f (x+kick s J); linarith
  have hd : r ≤ duration T f y := by
    rw [duration,le_div_iff₀ hpos,he]
    linarith only [mul_le_mul_of_nonneg_left hy' hr.le]
  have hd' : duration T f y ≤ 4*r := by
    rw [duration,div_le_iff₀ hpos,he]
    linarith only [mul_le_mul_of_nonneg_left hy hr.le]
  rw [received,cost,if_pos hp,invoice,indicator_of_mem
    (show s ∈ Ioc 0 (duration T f y) from ⟨hs',hs.2.trans hd⟩)]
  refine (compare_target hf hn hu (bracket_local hk x) hy h k).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (hr.trans_le hd)]
  refine (mul_le_mul_of_nonneg_left hd' (mul_nonneg (by positivity) (target_nn hf _ _ y))).trans ?_
  unfold rebate
  exact le_of_eq (by ring)

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
