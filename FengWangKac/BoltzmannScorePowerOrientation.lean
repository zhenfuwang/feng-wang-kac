import FengWangKac.BoltzmannScorePowerFrame

/-! # A positive fraction of collisions have a prescribed forward component -/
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

theorem symmetrize (hF : Expected (spinLaw 0) F B) (hn : ∀ J, 0 ≤ F J)
    (h : ∀ J, ‖partner x J‖ ≤ 4 → 1 ≤ ⟪(e:Velocity),spinTangent J⟫_ℝ → C ≤ F J)
    (d : Direction) (hd : dot d pole = 0) :
    ∃ G : Spin → ℝ, Expected (spinLaw 0) G (B+B) ∧ (∀ J, 0 ≤ G J) ∧
      ∀ J, ‖partner x J‖ ≤ 4 → 1 ≤ |projection e d J| → C ≤ G J := by
  obtain ⟨T,hT,hp,ht⟩ := tangents d hd
  obtain ⟨U,hU,hu,hq⟩ := transverse_flip 0
  have hi {V : Spin → Spin} (hv : MeasurePreserving V (spinLaw 0) (spinLaw 0)) :
      Expected (spinLaw 0) (fun J => F (V J)) B :=
    ⟨hv.integrable_comp_of_integrable hF.integrable,
      (integral_preserving hv hF.integrable.aestronglyMeasurable).trans_le hF.le⟩
  refine ⟨_,(hi hT).add (hi (hU.comp hT)),fun J => add_nonneg (hn _) (hn _),?_⟩
  intro J hj hy
  change C ≤ F (T J) + F (U (T J))
  rcases le_abs.mp hy with hz|hz
  · exact (h (T J) ((hp x J).symm ▸ hj) ((ht e J).symm ▸ hz)).trans
      (le_add_of_nonneg_right (hn _))
  exact (h (U (T J)) (by rwa [hq,hp]) (by rw [hu,inner_neg_right,ht]; linarith)).trans
    (le_add_of_nonneg_left (hn _))

theorem orientation (hF : Expected (spinLaw 0) F B) (hn : ∀ J, 0 ≤ F J)
    (h : ∀ J, ‖partner x J‖ ≤ 4 → ‖z‖ ≤ ⟪z,spinTangent J⟫_ℝ → C ≤ F J) :
    (π*4/3) * C ≤ 4*B := by
  let e := axis z
  have h₀ (J : Spin) (hp : ‖partner x J‖ ≤ 4)
      (ht : 1 ≤ ⟪(e:Velocity),spinTangent J⟫_ℝ) : C ≤ F J := by
    apply h J hp
    have he := mul_le_mul_of_nonneg_left ht (norm_nonneg z)
    rw [mul_one,← real_inner_smul_left,axis_eq] at he
    exact he
  obtain ⟨u,v,hu,hv,hs⟩ := perpendicular_axes pole
  obtain ⟨G,hG,hg,ha⟩ := symmetrize hF hn h₀ u hu
  obtain ⟨H,hH,hh,hb⟩ := symmetrize hF hn h₀ v hv
  obtain ⟨y,hy⟩ := choose_center x e
  have hp : MeasurePreserving (partner x) (spinLaw 0) volume :=
    (volume.measurePreserving_sub_left x).comp (Raw.volume_spoke 0)
  let a : Velocity → ℝ := (closedBall y 1).indicator fun _ => C
  have hi : Integrable a := (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
    measurableSet_closedBall
  have he : (∫ J, a (partner x J) ∂spinLaw 0) = (π*4/3)*C := by
    rw [integral_preserving hp hi.aestronglyMeasurable]
    unfold a
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,volume_velocity_ball _ zero_le_one,
      smul_eq_mul,one_pow,mul_one]
  rw [← he]
  refine (integral_mono (hp.integrable_comp_of_integrable hi) (hG.add hH).integrable
    (fun J => ?_)).trans ((hG.add hH).le.trans_eq (by ring))
  rw [Function.comp_apply]
  by_cases hJ : partner x J ∈ closedBall y 1
  · rw [show a (partner x J) = C from indicator_of_mem hJ _]
    obtain ⟨h₁,h₂⟩ := hy _ hJ
    rw [partner,sub_sub_cancel] at h₂
    rcases choose_axis e u v hs h₂ with he|he
    · exact (ha J h₁ he).trans (le_add_of_nonneg_right (hh _))
    exact (hb J h₁ he).trans (le_add_of_nonneg_left (hg _))
  rw [show a (partner x J) = 0 from indicator_of_notMem hJ _]
  exact add_nonneg (hg _) (hh _)

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
