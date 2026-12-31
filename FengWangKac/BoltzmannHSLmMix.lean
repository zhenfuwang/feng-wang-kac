import FengWangKac.BoltzmannHSLmPower

/-! # Power bounds for a sum of angular laws -/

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



theorem Adds.power (h : Adds b b₁ b' ε)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : PowerAngles b₁ β₁ ν₁ (π/2) l₁ D₁)
    (hν : ν₀ ≤ ν₁) (hε : 0 < ε) :
    PowerAngles b' (fun s => β s + ε * β₁ s) ν₁ (π/2) (ε*l₁)
      (D * (π/2)^(ν₁-ν₀) + ε*D₁) := by
  have hp (s) (hs : s ∈ Ioc 0 (π/2)) : 0 ≤ β s :=
    ((mul_pos hb.lower_pos (Real.rpow_pos_of_pos hs.1 _)).trans_le (hb.lower s hs)).le
  have hq (s) (hs : s ∈ Ioc 0 (π/2)) : 0 ≤ β₁ s :=
    ((mul_pos hc.lower_pos (Real.rpow_pos_of_pos hs.1 _)).trans_le (hc.lower s hs)).le
  have hi := hb.upper_pos
  have hj := hc.upper_pos
  refine ⟨h.folded hb.folded hc.folded,hb.measurable.add
    (measurable_const.mul hc.measurable),hc.exponent,hb.angle,mul_pos hε hc.lower_pos,
    by positivity,?_,?_,?_⟩
  · rw [h.angle hε.le,Measure.restrict_add,Measure.restrict_smul,hb.marginal,hc.marginal,
      ← withDensity_smul _ hc.measurable.ennreal_ofReal,
      ← withDensity_add_left hb.measurable.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [ENNReal.ofReal_add (hp s hs) (mul_nonneg hε.le (hq s hs)),ENNReal.ofReal_mul hε.le]
  · intro s hs
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hc.lower s hs) hε.le).trans
      (le_add_of_nonneg_left (hp s hs))
  intro s hs
  rw [add_mul,mul_assoc ε,mul_assoc D]
  refine add_le_add ((hb.upper s hs).trans ?_) (mul_le_mul_of_nonneg_left (hc.upper s hs) hε.le)
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.1.le hs.2 (sub_nonneg.mpr hν))
      (Real.rpow_nonneg hs.1.le _))) hi.le
  rw [← Real.rpow_add hs.1]
  congr 1
  ring

end Continuation.Viscosity
end FengWangKac.Boltzmann
