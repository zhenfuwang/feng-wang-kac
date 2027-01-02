import FengWangKac.BoltzmannEntropyCompactSmall
import FengWangKac.BoltzmannImpactChange
import FengWangKac.BoltzmannHSEkProduct

/-! # Dilation estimate for the larger outgoing frequency -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

def charge (ψ : Velocity → ℝ) (p : Impact) := ψ (-(outgoing (0,p.1) p.2).2)

theorem measurable_charge (hm : Measurable ψ) : Measurable (charge ψ) :=
  hm.comp (continuous_outgoing.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).snd.neg.measurable

theorem post (hm : Measurable ψ) (hp : ∀ x, 0 ≤ ψ x) (hi : Integrable ψ)
    (hs : FoldAngle s) :
    Expected (spinLaw 0) (fun x => charge ψ (draw 0 s x)) (8*∫ x, ψ x) := by
  have h := scaled_input 0 (s/2) hm hi hp hs.half_lower
  refine h.mono_ae ((measurable_charge hm).comp
    ((measurable_draw 0).comp (measurable_const.prodMk measurable_id))) (ae_of_all _ fun _ =>
    hp _) ?_
  filter_upwards [spinLaw_pos 0] with x hx
  simp only [charge,draw_outgoing 0 s hx,partner_half,zero_sub,neg_neg,Spread.weight,
    neg_zero,Real.rpow_zero,one_mul,le_refl]

theorem post_all (hb : b.Cutoff) (hfold : b.Folded)
    (hm : Measurable ψ) (hp : ∀ x, 0 ≤ ψ x) (hi : Integrable ψ) :
    Expected ((spinLaw 0).prod (angleMeasure b)) (fun p => charge ψ (impactMap 0 p))
      (b.mass*(8*∫ x, ψ x)) := by
  haveI := hb.angleFinite
  have hc : Expected (angleMeasure b) (fun _ => 8*∫ x, ψ x) (b.mass*(8*∫ x, ψ x)) := by
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,smul_eq_mul,Measure.real,angleMeasure_mass hb,
      ENNReal.toReal_ofReal hb.mass_pos.le]
  refine Fisher.Temporal.reverse (Fisher.Temporal.joint
    ((measurable_charge hm).comp (measurable_draw 0)) (fun _ => hp _) hc ?_)
  filter_upwards [angleMeasure_range hfold] with s hs
  exact post hm hp hi hs

theorem impact (hb : b.Cutoff) (hfold : b.Folded)
    (hm : Measurable ψ) (hp : ∀ x, 0 ≤ ψ x) (hi : Integrable ψ) :
    Expected (volume.prod surface) (fun p => partnerRate b 0 0 p * charge ψ p)
      (b.mass*(8*∫ x, ψ x)) := by
  have h := post_all hb hfold hm hp hi
  exact ⟨(impact_integrable b 0 0 (measurable_charge hm)).mp h.integrable,
    (impact_integral b 0 0 (measurable_charge hm)).symm.le.trans h.le⟩

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
