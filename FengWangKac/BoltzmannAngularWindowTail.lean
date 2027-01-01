import FengWangKac.BoltzmannAngularWindowDecay

/-! # Uniform rapid decay of critical ball ratios at large velocities -/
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

theorem tail (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (h : Cone u T D₁ ν₀ κ a B)
    (hj : 0 < j) (hε : 0 < ε) :
    ∃ Y > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (T-D₁*r^ν₀) T,
      ∀ y : Velocity, Y ≤ bracket y →
      (bracket y ^ j)^3 * sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  have hn := hb.exponent.1
  have hu : ν₀ < 1 := by linarith only [S.soft.1,hk,he]
  have hk' : κ < 3 := by linarith only [S.soft.1,hn,he]
  obtain ⟨w₀,hs,hh⟩ := tuning_offset (show 2 ≤ 2+4/ν₀ by
    exact le_add_of_nonneg_right (by positivity)) (show κ ∈ Ico (2:ℝ) 3 from ⟨hk,hk'⟩)
    hn (j*3)
  have hw : 3 < (w₀.b-w₀.k)*ν₀ := by
    rw [hh,add_sub_cancel_left,add_mul,div_mul_cancel₀ _ hn.ne']
    linarith
  obtain ⟨c₀,hc,hF⟩ := reserve hl hb
  obtain ⟨G,hG⟩ := charges hb hu
  obtain ⟨C,hC⟩ := slope_exists w₀.n
  obtain ⟨H,hH⟩ := tilt w₀.n
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    ((decay hl hb hG hu hk he hc hF h hw hC hH).and
      (large_cost (sub_pos.mpr hs) hε 1))
  refine ⟨max 1 Y,lt_max_of_lt_left one_pos,?_⟩
  intro r hr t ht y hy
  have hb' : bracket y ≤ 4+‖y‖ := by nlinarith [bracket_sq y,norm_nonneg y]
  obtain ⟨hc',hε'⟩ := hY _ (((le_max_right _ _).trans hy).trans hb')
  have hr' := hr.1
  have h₀ : 0 < 4+‖y‖ := by positivity
  have h₁ : ‖y-y‖ ≤ zone ((4+‖y‖)^w₀.b) r := by
    rw [sub_self,norm_zero,zone]
    positivity
  have h₂ := (hc' y rfl r hr t ht y h₁)
  have h₃ := pow_le_pow_left₀ (Real.rpow_nonneg (bracket_pos y).le j)
    (Real.rpow_le_rpow (bracket_pos y).le hb' hj.le) 3
  have hd := hl.density _ ((sub_nonneg.mpr (h.past r hr)).trans ht.1)
  refine (mul_le_mul h₃ h₂ (CapMass.cap_nonneg hd _ _) (by positivity)).trans ?_
  rw [← mul_assoc,← Real.rpow_mul_natCast h₀.le,← Real.rpow_add h₀]
  push_cast
  rw [one_mul,neg_sub] at hε'
  exact mul_le_mul_of_nonneg_right (by rwa [← sub_eq_add_neg]) (by positivity)

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
