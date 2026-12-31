import FengWangKac.BoltzmannHSEmFisher

/-! # Independent radii in the local estimate for Fisher information -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

def cost (f : Velocity → ℝ) (S : Shell) (v₀ : Velocity) (s t : ℝ) :=
  {e : Direction | (atDirection S e).1 ∈ closedBall v₀ s}.indicator
    (fun e => product f f (atDirection S e) * (1/(t * (S.2:ℝ)^2)))

def rest (f : Velocity → ℝ) (S : Shell) (v₀ : Velocity) (s t δ : ℝ) (e : Direction) :=
  twoWide f S v₀ δ e + cost f S v₀ s (t*δ^2) e +
    cost f S v₀ ((1+(S.2:ℝ))*δ) ((δ^2)/t^6) e

/-- The target radius s, angular radius δ and transition parameter t are
independent. Taking t=s/δ lets errors in the larger ball be absorbed. -/
def CapEstimate (b : Angular) (ν₀ K : ℝ) : Prop :=
  ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
    ∀ δ ∈ Ioc (0:ℝ) (1/4), ∀ ⦃s t : ℝ⦄, s ≤ δ → 0 < t → ∀ S : Shell, ∀ v₀ : Velocity,
    (∫⁻ e, ENNReal.ofReal (target f S v₀ s e) ∂surface) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀) * Fisher.circle b (sectionAt (Center.cost f) S) +
        ∫⁻ e, ENNReal.ofReal (rest f S v₀ s t δ e) ∂surface)

open Two (variance variance_nonneg gradient gradient_control split_power)

theorem gradient_square (hd : 0 < δ) (hr : 0 < r) (ht : 0 < t) (z : ℝ) :
    256 * (7*z^6/(δ*r))^2 ≤
      16384 * (z^14 * (1/(t*δ^2*r^2)) + 1/(δ^2/t^6*r^2)) := by
  calc
    _ = (12544 * (t*z^12)) / (t*δ^2*r^2) := by field_simp; ring
    _ ≤ (16384 * (z^14 + t^7)) / (t*δ^2*r^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [split_power ht z,show 0 ≤ t*z^12 by positivity]
    _ = _ := by field_simp


theorem transverse (v w Z : Velocity) (ht : 0 < t) (hd : 0 < δ) (hr : 0 < r)
    (he : e ∈ HSL.cap (d:Velocity) δ) :
    bump d δ e ^ 14 * (‖cross d Z‖^2 - 16384*(1/(t*δ^2*r^2))) ≤
      4 * (bump d δ e ^ 14 * ⟪cross e (v-w),cross d Z⟫_ℝ +
        2/r * gradient (cross d Z) d δ e) +
      16384 * (variance v w Z δ + 1/(δ^2/t^6*r^2)) := by
  have hm : bump d δ e ^ 7 ∈ Icc (0:ℝ) 1 := by
    have h := bump_mem d e δ
    exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩
  have hx := transfer (cross d Z) (cross d Z) (cross e (v-w)) hm
    (by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans (cross_diff v w Z he))
    (cross_diff v w Z he) (gradient_control (cross d Z) hd hr he)
  simp only [← pow_mul,Nat.reduceMul] at hx
  have h := triple_sq ‖v+w-Z‖ (δ*‖v‖) ‖w‖
  have hn := variance_nonneg v w Z δ
  unfold variance at hn ⊢
  linarith only [hx,h,hn,gradient_square hd hr ht (bump d δ e)]

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
