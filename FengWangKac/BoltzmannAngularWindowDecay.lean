import FengWangKac.BoltzmannAngularWindowChoice
import FengWangKac.BoltzmannAngularWindowCone

/-! # A complete descent at large velocities in an unweighted angular cone -/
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
namespace AngularWindow
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}
variable {w₀ : Tuning κ ν₀} {D₁ η₁ ℓ₁ σ₃ ρ₄ ρ₅ : ℝ}

theorem decay (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hu : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hF : ∀ t ≥ (0:ℝ), Reservoir (u t) c₀)
    (h : Cone u T D₁ ν₀ κ a B) (hw : 3 < (w₀.b-w₀.k)*ν₀)
    (hs : Slope w₀.n C) (h₀ : Tilt w₀.n H) :
    ∀ᶠ Y in atTop, ∀ y : Velocity, Y = 4+‖y‖ → ∀ r ∈ Ioc (0:ℝ) a,
      ∀ t ∈ Icc (T-D₁*r^ν₀) T, ∀ z, ‖z-y‖ ≤ zone (Y^w₀.b) r →
        sample (CapMass.cap r) (u t) z ≤ Y^(-w₀.s)*r^κ := by
  have hn := hb.exponent.1
  have hα : 6*(ν₀/6) = ν₀ := by ring
  have hl' := half_pos hb.lower_pos
  have hk' : 0 < κ := by linarith
  have hpower := (tendsto_rpow_atTop hn).comp
    (tendsto_rpow_atTop (zero_lt_one.trans w₀.radius_pos))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    entry hl hk' h.radius (6*w₀.p) w₀.s,
    choice w₀ (CapMass.nearCost γ G) H C G B hc hl' hn hα,
    waiting w₀ hw hc hl' h.length (zero_lt_one.trans_le h.size),
    hpower.eventually (eventually_ge_atTop 2)] with Y hY hent hgear hwait h₁
  intro y hy
  let R := Y^w₀.b
  have hp := zero_lt_one.trans_le hY
  have hR : 0 < R := by unfold R; positivity
  refine LogMorrey.descend a ?_
  intro r hr ih t ht z hz
  have hz' := hz.trans (min_le_left _ _)
  have h₂ : Y ≤ 6*bracket z := by
    linarith only [hy,norm_sub_le_norm_sub_add_norm_sub y z 0,
      show ‖y-z‖ ≤ 1 by rwa [norm_sub_rev],
      show ‖y-0‖ = ‖y‖ by simp,show ‖z-0‖ = ‖z‖ by simp,
      norm_le_bracket z,bracket_ge_one z]
  have h₃ : 2+‖z‖ ≤ Y := by
    have h₃ := norm_add_le (z-y) y
    rw [sub_add_cancel] at h₃
    linarith
  rcases le_total a (Y^(6*w₀.p)*r) with ha|ha
  · exact hent z h₂ t ((sub_nonneg.mpr (h.past _ hr)).trans ht.1) r hr ha
  obtain ⟨J,L,Q,Z₁,hrr,hg'⟩ := hgear hr.1 h.radius.2 ha
  obtain ⟨s,hst,hs',hsub⟩ := lookback h hr.1 ht hR hrr h₁
  have hr' : R*r ∈ Icc (2*r) a :=
    ⟨mul_le_mul_of_nonneg_right hg'.strict hr.1.le,hrr⟩
  refine step hl hb hg hu hk he hc hs h₀ w₀.index hg' hr.1 h.size hα h₃ hst.1 hst.2 hs'
    hwait (fun _ h' => hF _ (hst.1.trans h'.1))
    (fun _ h' => h.growth _ ⟨mul_pos hR hr.1,hrr⟩ _ (hsub h')) ?_
  intro t' ht' v hv
  refine (ih _ hr' t' (hsub ht') v (nesting hg' hr.1 hz hv)).trans ?_
  have hr₀ := hr.1
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (by norm_num : (1:ℝ) ≤ 2)) (by positivity)

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
