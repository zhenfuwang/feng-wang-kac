import FengWangKac.BoltzmannHSLmTilt

/-! # Changing a folded angular power by a measurable tilt -/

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



theorem raise_power (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₁ ∈ Ioo ν₀ 2) : ∃ b₁ β₁, PowerAngles b₁ β₁ ν₁ (π/2) l D := by
  let d := ν₀ - ν₁
  have hd : ν₀ < 2 + d := by unfold d; linarith only [hν.2]
  have he : d < 0 := sub_neg.mpr hν.1
  let b₁ := boostedLaw hb hd he
  have hx : b₁.Folded := by
    intro x h
    apply hb.folded
    intro hz
    apply h
    change b x * _ = 0
    rw [hz,zero_mul]
  let W := fun s : ℝ => ENNReal.ofReal (s^d)
  have hw : Measurable W := by unfold W; fun_prop
  have hm : Measurable (fun θ => ENNReal.ofReal (b (cos θ))) :=
    (b.measurable.comp measurable_cos).ennreal_ofReal
  have hq : (angleMeasure b₁).restrict (Ioc 0 (π/2)) =
      ((angleMeasure b).restrict (Ioc 0 (π/2))).withDensity W := by
    rw [angleMeasure,angleMeasure,restrict_withDensity measurableSet_Ioc,
      restrict_withDensity measurableSet_Ioc,← withDensity_mul _ hm hw]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change ENNReal.ofReal (b (cos s) * (arccos (cos s))^d) =
      ENNReal.ofReal (b (cos s)) * ENNReal.ofReal (s^d)
    rw [arccos_cos hs.1.le (by linarith [hs.2,pi_pos]),ENNReal.ofReal_mul (b.nonneg _)]
  have hs (s : ℝ) (hp : 0 < s) : s^(-1-ν₀)*s^d = s^(-1-ν₁) := by
    rw [← Real.rpow_add hp]
    congr 1
    unfold d
    ring
  refine ⟨b₁,fun s => β s * s^d,hx,hb.measurable.mul (measurable_id.pow_const d),
    ⟨hb.exponent.1.trans hν.1,hν.2⟩,hb.angle,hb.lower_pos,hb.upper_pos,?_,?_,?_⟩
  · rw [hq,hb.marginal,← withDensity_mul _ hb.measurable.ennreal_ofReal hw]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    exact (ENNReal.ofReal_mul' (Real.rpow_nonneg h.1.le d)).symm
  · intro s h
    rw [← hs s h.1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.lower s h) (Real.rpow_nonneg h.1.le _)
  intro s h
  rw [← hs s h.1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb.upper s h) (Real.rpow_nonneg h.1.le _)

end Continuation.Viscosity
end FengWangKac.Boltzmann
