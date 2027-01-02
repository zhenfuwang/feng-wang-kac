import FengWangKac.BoltzmannAngularPressureBalance
import FengWangKac.BoltzmannAngularPressureOuter

/-! # A critical angular condition for the signed average of slab returns -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

def Angles (u : ℝ → Velocity → ℝ) (s T κ : ℝ) : Prop :=
  ∀ μ > (0:ℝ), ∃ J ≥ (1:ℝ), ∃ B > (0:ℝ), ∀ a > (0:ℝ),
    ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ x,
      Transverse.AngularBound (normalize (outer (u t) x κ a) B) x (3/(4*J)) (μ*J^(3-κ))

theorem denormalize (hf : Density f) (hB : 0 < B)
    (h : Expected volume
      (fun w => normalize (outer f x κ (L*r)) B w * Transverse.sectionMass f x J r w)
      (η*J^2*r^κ)) :
    Combined f x κ L J r η (η*J^2*B) := by
  have hp := total_pos (outer_nonneg hf x κ (L*r)) hB
  have hi := h.scale hp.le
  have he : (fun w => total (outer f x κ (L*r)) B *
      (normalize (outer f x κ (L*r)) B w * Transverse.sectionMass f x J r w)) =
      (fun w => outer f x κ (L*r) w * Transverse.sectionMass f x J r w) := by
    funext w
    rw [normalize,← mul_assoc,mul_inv_cancel_left₀ hp.ne']
  rw [he] at hi
  refine ⟨hi.integrable,hi.le.trans_eq ?_⟩
  unfold total
  ring

theorem Angles.averaged (h : Angles u s T κ) (hk : 0 < κ) (hK : 1 ≤ K)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) : Averaged u s T κ := by
  intro η hη
  obtain ⟨b₀,hb,μ,hμ,hc⟩ := AngularPressure.choose hK hη κ
  obtain ⟨J,hj,B,hB,ha⟩ := h μ hμ
  refine ⟨J,hj,fun L hL => ⟨η*J^2*B,by positivity,?_⟩⟩
  intro r hr
  have h₀ := mul_pos (lt_of_lt_of_le (by positivity : 0 < J^2) hL) hr
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ha _ h₀] with t ht hu
  intro x
  have hd := hm t (Ioc_subset_Icc_self ht)
  have hp := source hd.density hk h₀ hB x
  have hh := hu x
  rw [show (3:ℝ)/(4*J) = (3*r)/(4*J*r) by field_simp] at hh
  have hs := hp.crossings (by positivity : 0 < 3*r)
    (by positivity : 0 < 4*J*r) (by positivity : 0 < μ*J^(3-κ)) hh
  have he : (∫ v in closedBall x (32*J*r), u t v) ≤ 2*(K*32^κ*J^κ*r^κ) := by
    refine (hd.ball _ (by positivity) x).trans ?_
    rw [Real.mul_rpow (by positivity) hr.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) (by positivity)]
    linarith only [show 0 < K*32^κ*J^κ*r^κ by positivity]
  have hi := hp.sections (n := 0) hd.density hj hr hs he (by positivity : 0 ≤ K*r^κ)
    (fun v _ => by rw [pow_zero,one_mul]; exact hd.cap hr v)
    (by positivity : 0 < b₀*J^(κ-2))
  exact denormalize hd.density hB ⟨hi.integrable,hi.le.trans (hc _ hj _ hr)⟩

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
