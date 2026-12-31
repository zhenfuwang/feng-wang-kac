import FengWangKac.BoltzmannVelocityWeightPrice
import FengWangKac.BoltzmannHSLmVariation
import FengWangKac.BoltzmannHSLmFatou

/-! # A common upper bound for all viscosity kernels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedLimit

open Fisher Fisher.Weighted Fisher.VelocityWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}

theorem first_eq (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    angleMoment b 1 = ClassicalUpgrade.moment b := by
  have hi := firstMoment hb hν
  apply (ENNReal.ofReal_eq_ofReal_iff (angleMoment_nonneg b 1) hi.nonneg).mp
  rw [ClassicalUpgrade.moment, ofReal_integral_eq_lintegral_ofReal hi.first
    ((angleMeasure_range hi.folded).mono fun _ hs => hs.1.le),
    angleMeasure_lintegral b (by fun_prop), ← angular_first hb hν pole]
  simp only [powerWeight,Real.rpow_one,ENNReal.ofReal_mul (b.nonneg _)]

def kernelCap (S : Scheme b γ f) :=
  81/2*(36*((b.betaTwo+S.extra.betaTwo)/4 +
    (ClassicalUpgrade.moment b + ClassicalUpgrade.moment S.extra))*radialPrice γ)

theorem price_bound (S : Scheme b γ f) (n : ℕ) :
    Fisher.VelocityWeight.price (S.law n) (exponent γ n) ≤ kernelCap S := by
  have hm : ClassicalUpgrade.moment (S.law n) ≤
      ClassicalUpgrade.moment b + ClassicalUpgrade.moment S.extra := by
    rw [(S.adds n).first (S.range n).1.le S.base S.first]
    exact add_le_add le_rfl (mul_le_of_le_one_left S.first.nonneg (S.range n).2)
  have hr : radialPrice (exponent γ n) ≤ radialPrice γ := by
    have h := radial_mono (reduced_soft S.soft) (reduced_soft (S.kinetic n))
      (by unfold reduced; linarith only [(exponent_range S.below n).1])
    exact add_le_add (add_le_add le_rfl h) le_rfl
  obtain ⟨_,_,_,_,hb,hν⟩ := S.angular n
  rw [← first_eq hb hν] at hm
  have ha := (angleMoment_nonneg (S.law n) 1).trans hm
  have ht := (S.law n).second_pos
  have hh := S.angle_bound n
  have hh' := ht.trans_le hh
  have hp := radialPrice_pos (exponent γ n)
  unfold Fisher.VelocityWeight.price kernelCap
  gcongr

end WeightedLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
