import FengWangKac.BoltzmannScorePowerFee

/-! # Cancellation of the angular scale at the exact exponent -/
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

theorem fee_oriented (hf : LogSlice f c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hu : ν₀ ≤ 1) (hm : 0 < m) (hl : Floor f m)
    (hr : 0 < r) (hc : r * bracket x ≤ 1/32) (hz : 0 < magnitude f x)
    (he : T = r * magnitude f x)
    (hi : Integrable (Function.uncurry (diffusion (k+5) γ f x)) (Spatial.angular b))
    (hj : Integrable (Function.uncurry (received k ν₀ T f x)) region) :
    (π*4/3) * target k ν₀ f x ≤ 4 * (1024 * (magnitude f x ^ ν₀ / r) *
      (4/m * (enlarge k * (hour (k+5) b γ f x / (l*r^(-1-ν₀))) +
        densityWeight k f x * (r*(9*Fisher.information f)))) +
      2 * rebate k T * aggregate k ν₀ T f x) := by
  have hT : 0 < T := he.symm ▸ mul_pos hr hz
  have hp : 0 ≤ 1024 * (magnitude f x ^ ν₀ / r) := by positivity
  have hq : 0 ≤ 2 * rebate k T := mul_nonneg (by norm_num) (rebate_pos _ _).le
  have h₁ := (fee_total hf hb hγ hm hl hr hc hi).scale hp
  have h₂ := (response_total hf.density hT hj r).scale hq
  refine orientation (z := logGradient f x) (x := x) (h₁.add h₂) (fun J =>
    add_nonneg (mul_nonneg hp (fee_nn hf.density _ _ _ _))
    (mul_nonneg hq (response_nn hf.density hT _ _ _ _ _))) ?_
  intro J hJ ht
  refine (arc_bound hf hb.exponent.1.le hu hJ hr hc hz he ht k).trans ?_
  rw [fee,if_pos hJ,factor,densityWeight]
  exact le_of_eq (by ring)

def dissFactor (k : ℕ) (ν₀ T l m : ℝ) := 16384/m * enlarge k * T^ν₀ / l

def infoFactor (m : ℝ) := 16384/m * 9

theorem dissFactor_pos (k : ℕ) (ν₀ : ℝ) (hT : 0 < T) (hl : 0 < l) (hm : 0 < m) :
    0 < dissFactor k ν₀ T l m := by
  have := enlarge_pos k
  unfold dissFactor
  positivity

theorem infoFactor_pos (hm : 0 < m) : 0 < infoFactor m := by unfold infoFactor; positivity

theorem rescale (k : ℕ) (ν₀ : ℝ) (hr : 0 < r) (hz : 0 < Z)
    (hl : 0 < l) (hm : 0 < m) (he : T = r*Z) (U X I G : ℝ) :
    4 * (1024 * (Z ^ ν₀ / r) * (4/m * (enlarge k * (U / (l*r^(-1-ν₀))) +
        X * (r*(9*I)))) + 2 * rebate k T * G) =
      dissFactor k ν₀ T l m * U + infoFactor m * I * (X * Z ^ ν₀) +
        8 * rebate k T * G := by
  have ha : r^(-1-ν₀) = (r * r^ν₀)⁻¹ := by
    rw [show -1-ν₀ = -(1+ν₀) by ring,Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_one]
  have hp : T^ν₀ = r^ν₀ * Z^ν₀ := by rw [he,Real.mul_rpow hr.le hz.le]
  rw [dissFactor,infoFactor,ha,hp]
  have ht := Real.rpow_pos_of_pos hr ν₀
  field_simp
  ring

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
