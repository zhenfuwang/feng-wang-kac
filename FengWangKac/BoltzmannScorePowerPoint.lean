import FengWangKac.BoltzmannScorePowerSplit
import FengWangKac.BoltzmannScorePowerPartners

/-! # A pointwise comparison to weighted dissipation on the compact partner region -/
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

def densityWeight (k : ℕ) (f : Velocity → ℝ) (x : Velocity) := bracket x ^ (k+2) * f x

theorem densityWeight_pos (hf : PositiveDensity f) (k : ℕ) (x : Velocity) :
    0 < densityWeight k f x := mul_pos (pow_pos (bracket_pos x) _) (hf.pos _)

def Floor (f : Velocity → ℝ) (m : ℝ) : Prop := ∀ w, ‖w‖ ≤ 5 → m ≤ f w

theorem floor_bell (hc : 0 < c₀) (ha : 0 < A₀) (hl : ∀ v, bell c₀ A₀ v ≤ f v) :
    Floor f (c₀ * exp (-A₀*5^2)) := by
  intro w hw
  refine le_trans ?_ (hl w)
  unfold bell
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (by linarith))) hc.le

theorem compare_error (hl : Floor f m) (hJ : ‖partner x J‖ ≤ 4) (hk : ‖kick s J‖ ≤ 1) :
    m * (magnitude f (partner x J)^2 + magnitude f (partner x J - kick s J)^2) ≤
      error f x s J := by
  have he := hl (partner x J) (by linarith)
  have he' := hl (partner x J - kick s J) ((norm_sub_le _ _).trans (by linarith))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (mul_le_mul_of_nonneg_right he' (sq_nonneg _))

theorem point (hf : PositiveDensity f) (hγ : VerySoft γ)
    (hm : 0 < m) (hl : Floor f m) (hJ : ‖partner x J‖ ≤ 4)
    (hj : 0 < J.1) (hk : ‖kick s J‖ ≤ 1) (k : ℕ) :
    densityWeight k f x * defect f x s J ≤
      4/m * (enlarge k * diffusion (k+5) γ f x s J + densityWeight k f x * error f x s J) := by
  let p := (x,partner x J)
  let q := (x+kick s J,partner x J - kick s J)
  let H := PowerWeight.Retained.gain (k+5) f p q
  have hd : diffusion (k+5) γ f x s J = |J.1|^γ * (f x * f (partner x J) * H) := by
    change |J.1|^γ * (product f f (x,(draw x s J).1) * PowerWeight.Retained.gain
      (k+5) f (x,(draw x s J).1) (outgoing (x,(draw x s J).1) (draw x s J).2)) = _
    rw [draw_outgoing x s hj,draw_partner]
    rfl
  let X := bracket x^(k+2)
  let Y := enlarge k * |J.1|^γ
  let V := magnitude f p.2^2 + magnitude f q.2^2
  have hi : 0 ≤ X := pow_nonneg (bracket_pos x).le _
  have hy : 0 ≤ Y := mul_nonneg (enlarge_pos k).le (by positivity)
  have he : X * defect f x s J ≤ 4*Y*H + 4*X*V :=
    single (k+5) f p q hi hy (compare_weight hγ hJ hj hk k)
  have hv : m*V ≤ error f x s J := compare_error hl hJ hk
  have hh : m * (Y * H) ≤ f (partner x J) * (Y * H) :=
    mul_le_mul_of_nonneg_right (hl _ (by linarith only [hJ]))
      (mul_nonneg hy (PowerWeight.Retained.gain_nonneg _ _ _ _))
  have hx := hf.pos x
  rw [hd,div_mul_eq_mul_div,le_div_iff₀ hm]
  change X*f x * _ * m ≤ _
  have h₁ : X * f x * defect f x s J * m ≤
      4*(Y*(f x * f (partner x J)*H)+X*f x *error f x s J) := by
    linarith only [mul_le_mul_of_nonneg_left he (mul_pos hx hm).le,
      mul_le_mul_of_nonneg_left hv (mul_nonneg hi hx.le),mul_le_mul_of_nonneg_left hh hx.le]
  exact h₁.trans (le_of_eq (by unfold Y X densityWeight; ring))

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
