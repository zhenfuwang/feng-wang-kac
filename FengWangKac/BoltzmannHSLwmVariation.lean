import FengWangKac.BoltzmannHSLwmTransfer

/-! # Uniform variation bounds for mollified particle densities -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

open Sums

structure FisherLaw (F : Configuration n → ℝ) (I : ℝ) : Prop where
  integrable : Integrable F
  nonneg : ∀ᵐ V ∂volume, 0 ≤ F V
  mass : (∫ V,F V) = 1
  level : 0 ≤ I
  fisher : ParticleFisherBound F I

theorem law (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) :
    FisherLaw (marginalDensity hk (particles hf hb.folded hγ n t))
      (√(Fisher.information f₀)) := by
  have hl := ((LongTime.law hf hb.folded hγ hn ht).entropy_pair hf.density hf.bounds).marginal
    hf.density hk
  exact ⟨hl.integrable_left,hl.nonneg,hl.mass,sqrt_nonneg _,bound hf hb hν hγ hg hd hn hk ht⟩

theorem FisherLaw.score_norm (hf : FisherLaw F I) {B : Configuration n → Configuration n}
    (hb : HasWeakScore F B) (i : Fin n) (hs : Integrable (fun V => ‖B V i‖^2*F V))
    (hh : (∫ V, ‖B V i‖^2 * F V) ≤ I^2) :
    (∫ V, ‖F V • B V i‖) ≤ I := by
  let r := ∫ V, ‖F V • B V i‖
  have hu := (hb.integrable i).norm
  have ht : 2*r*r ≤ I^2 + r^2 := by
    calc
      2*r*r = ∫ V, 2*r*‖F V • B V i‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ V, ‖B V i‖^2 * F V + r^2 * F V := by
        refine integral_mono_ae (hu.const_mul _) (hs.add'' (hf.integrable.const_mul _)) ?_
        filter_upwards [hf.nonneg] with V hV
        rw [norm_smul,Real.norm_of_nonneg hV]
        linarith only [mul_nonneg hV (sq_nonneg (r-‖B V i‖))]
      _ ≤ _ := by
        rw [integral_add hs (hf.integrable.const_mul _),integral_const_mul,hf.mass,mul_one]
        exact add_le_add hh le_rfl
  exact le_of_sq_le_sq (by linarith only [ht]) hf.level

theorem FisherLaw.block (hf : FisherLaw F I) (m : ℕ) (i : Fin n) :
    Expected volume (fun V => ‖particleGradient (particleMollify m F) i V‖) I := by
  obtain ⟨B,hb,hs⟩ := hf.fisher.exists_weakScore hf.level hf.integrable hf.nonneg
  have hu := (hb.integrable i).norm
  have he : Expected volume (particleMollify m (fun V => ‖F V • B V i‖)) I :=
    ⟨particleMollify_integrable hu m,(particleMollify_integral hu m).trans_le
      (hf.score_norm hb i (hs i).1 (hs i).2)⟩
  have hc : ContDiff ℝ 2 (particleMollify m F) :=
    (particleMollify_smooth hf.integrable.locallyIntegrable m).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  refine he.mono (block_continuous hc i).norm.measurable (fun _ => norm_nonneg _) ?_
  intro V
  rw [hb.particleGradient_mollify hf.integrable]
  exact particleMollify_norm_le m _ _

theorem operator_bound (hf : DifferentiableAt ℝ F V) :
    ‖fderiv ℝ F V‖ ≤ ∑ i, ‖particleGradient F i V‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro W
  have he : W = ∑ i, injectionAt i (W i) := by
    funext i
    simp [Finset.sum_apply,injection_eq]
  conv_lhs => rw [he,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [injection_deriv hf]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm W i) (norm_nonneg _))

theorem FisherLaw.variation (hf : FisherLaw F I) (m : ℕ) :
    Expected volume (fun V => ‖fderiv ℝ (particleMollify m F) V‖) (n*I) := by
  have hs := particleMollify_smooth hf.integrable.locallyIntegrable m
  have h := Expected.sum Finset.univ fun i _ => hf.block m i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.mono (hs.continuous_fderiv (by simp)).norm.measurable (fun _ => norm_nonneg _)
    fun V => operator_bound (hs.differentiable (by simp) V)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
