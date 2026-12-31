import FengWangKac.BoltzmannHSUeGrid

/-! # Polynomial lower bounds on the averaged partner at large velocities -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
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

open Regularized.Transport

def partnerAt (v : Velocity) (X : Spin) (t : ℝ) :=
  v - X.1 • axisAt false X.2 t

theorem preserve {H : Spin → ℝ} (hi : Integrable H (spinLaw γ)) (U : Frame) :
    Integrable (fun X => H (X.1,X.2*U)) (spinLaw γ) ∧
    (∫ X, H (X.1,X.2*U) ∂spinLaw γ) = ∫ X, H X ∂spinLaw γ := by
  have hp : MeasurePreserving (fun X : Spin => (X.1,X.2*U)) (spinLaw γ) (spinLaw γ) :=
    (MeasurePreserving.id (radialLaw γ)).prod (measurePreserving_mul_right uniformFrame U)
  exact ⟨hp.integrable_comp_of_integrable hi,integral_preserving hp hi.aestronglyMeasurable⟩

def test (f g : Velocity → ℝ) (v : Velocity) (X : Spin) :=
  g (spinTangent X)*f (partner v X)

def shifted (f g : Velocity → ℝ) (v : Velocity) (t : ℝ) (X : Spin) :=
  g (spinTangent X)*f (partnerAt v X t)

theorem preserve_test (hi : Integrable (test f g v) (spinLaw γ)) (t : ℝ) :
    Integrable (shifted f g v t) (spinLaw γ) ∧
    (∫ X, shifted f g v t X ∂spinLaw γ) = ∫ X, test f g v X ∂spinLaw γ := by
  obtain ⟨U,hU⟩ := rotate_path false t
  have he : shifted f g v t = fun X : Spin => test f g v (X.1,X.2*U) := by
    funext X
    rw [shifted,test,partner,tangent_side,tangent_side,spoke_ray,partnerAt]
    simp only [(hU X.2).1,(hU X.2).2.1,sideAt,Bool.false_eq_true,if_false]
  rw [he]
  exact preserve hi U

def compactFloor (c A : ℝ) := c*exp (-A*7^2)

theorem compactFloor_pos (hc : 0 < c) (A : ℝ) : 0 < compactFloor c A :=
  mul_pos hc (exp_pos _)

theorem good_floor (hf : TwoGaussians f c C a A) (hz : point v z)
    (hs : 0 < X.1) (hw : ‖spinTangent X - z‖ ≤ 1) :
    ∃ n ∈ grid v, compactFloor c A ≤ f (partnerAt v X (sampleAngle v n)) := by
  obtain ⟨n,hn,hi⟩ := good_sample hz hs hw
  refine ⟨n,hn,le_trans ?_ (hf.lower _)⟩
  unfold compactFloor bell partnerAt
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hi 2)
      (neg_nonpos.mpr hf.exponent.le))) hf.lower_pos.le

theorem weight_bound (hγ : VerySoft γ) (hz : point v z)
    (hs : 0 < X.1) (hw : ‖spinTangent X - z‖ ≤ 1) :
    Spread.weight γ X ≤ (2*radius v)^3 := by
  obtain ⟨h₁,h₂⟩ := near_radius hz hs hw
  rw [Spread.weight,abs_of_pos hs,← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ X.1 by linarith [norm_nonneg v])
    (show -γ ≤ ((3:ℕ):ℝ) by norm_num; linarith [hγ.1])).trans ?_
  exact Real.rpow_le_rpow hs.le (by unfold radius; linarith [norm_nonneg v]) (by norm_num)

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
