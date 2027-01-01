import FengWangKac.BoltzmannScorePowerDisintegrate

/-! # A lower bound for the angular measure on a full grazing interval -/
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

abbrev window (r : ℝ) := (volume.restrict (Ioc 0 r)).prod (spinLaw 0)

theorem angle_domination (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : r ≤ π/2) :
    ENNReal.ofReal (l*r^(-1-ν₀)) • volume.restrict (Ioc 0 r) ≤ angleMeasure b := by
  have hw : Ioc 0 r ⊆ Ioc 0 (π/2) := Ioc_subset_Ioc_right hr
  have he := congrArg (fun μ : Measure ℝ => μ.restrict (Ioc 0 r)) hb.marginal
  dsimp only at he
  rw [restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict_of_subset hw,
    Measure.restrict_restrict_of_subset hw] at he
  refine le_trans ?_ (Measure.restrict_le_self (μ := angleMeasure b) (s := Ioc 0 r))
  rw [he,← withDensity_const]
  refine withDensity_mono ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
  exact ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs.1 hs.2 (by linarith [hb.exponent.1])) hb.lower_pos.le)
      (hb.lower s (hw hs)))

theorem domination (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : r ≤ π/2) :
    ENNReal.ofReal (l*r^(-1-ν₀)) • window r ≤ Spatial.angular b := by
  rw [window,← Measure.prod_smul_left]
  apply Measure.le_iff.mpr
  intro U hU
  rw [Spatial.angular,Measure.prod_apply hU,Measure.prod_apply hU]
  exact lintegral_mono' (angle_domination hb hr) le_rfl

theorem restricted (hf : PositiveDensity f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : 0 < r) (hr' : r ≤ π/2)
    (hi : Integrable (Function.uncurry (diffusion j γ f x)) (Spatial.angular b)) :
    Expected (window r) (Function.uncurry (diffusion j γ f x))
      (hour j b γ f x / (l*r^(-1-ν₀))) := by
  have hh := domination hb hr'
  have hp := mul_pos hb.lower_pos (Real.rpow_pos_of_pos hr (-1-ν₀))
  have he := integral_mono_measure hh (ae_of_all _ fun _ => diffusion_nonneg j hf _ _ _ _) hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal hp.le,smul_eq_mul] at he
  exact ⟨(integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top).mp (hi.mono_measure hh),(le_div_iff₀' hp).mpr he⟩

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
