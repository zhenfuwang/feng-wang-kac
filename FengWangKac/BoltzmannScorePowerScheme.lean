import FengWangKac.BoltzmannScorePowerStatic

/-! # A uniform kinetic estimate on the approximation scheme -/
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

theorem scheme (k : ℕ) (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ ≤ 1) :
    ∃ R > (0:ℝ), ∀ n, ∀ t ≥ 0, Expected volume (target k ν₀ (S.path n t))
      (R*(1+PolynomialLimit.dissipation (k+5) S n t)) := by
  obtain ⟨T,hT,h⟩ := static k
  obtain ⟨c₀,A₀,hl⟩ := CompactChaos.all_floor S hb
  have hx := hl 0 0 le_rfl
  let m := c₀ * exp (-A₀*5^2)
  have hm : 0 < m := mul_pos hx.amplitude (exp_pos _)
  obtain ⟨B,hB,hb'⟩ := UniformScore.uniform (k+5) S hb
  obtain ⟨M,hM,hm'⟩ := S.moments (2*((k+5)+1))
  let P := dissFactor k ν₀ T l m
  let Q := dataFactor m T (Fisher.information f)
  have hp : 0 < P := dissFactor_pos k ν₀ hT hb.lower_pos hm
  have hq : 0 < Q := dataFactor_pos hm hT (Weighted.information_nonnegative f)
  refine ⟨(P+Q*(M+B))/((π*4/3)/2),by positivity,fun n t ht => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have hl' := floor_bell hx.amplitude hx.exponent (hl n t ht).lower
  refine (h hs hb (S.kinetic n) hu hm hl').trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd : PowerWeight.Retained.diss (k+5) b (exponent γ n) (S.path n t) ≤
      PolynomialLimit.dissipation (k+5) S n t :=
    WeightedEndpoint.dominates (k+5) hs (S.kinetic n) hb.folded (Partial.Dominates.of_scheme S n)
  have he : 0 ≤ PolynomialLimit.dissipation (k+5) S n t :=
    PowerWeight.Retained.diss_nonneg _ _ _ hs.density
  have ha : dataFactor m T (Fisher.information (S.path n t)) ≤ Q :=
    add_le_add_left (mul_le_mul_of_nonneg_left (S.information n ht) (infoFactor_pos hm).le) _
  have hf := mul_le_mul ha (add_le_add (hm' n t ht) (hb' n t ht))
    (add_nonneg (Relaxation.moment_nonneg hs.density _) (PowerWeight.info_nonneg _ _)) hq.le
  unfold budget
  refine (add_le_add (mul_le_mul_of_nonneg_left hd hp.le) hf).trans ?_
  linarith only [hp,mul_nonneg (mul_nonneg hq.le (add_nonneg hM.le hB.le)) he]

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
