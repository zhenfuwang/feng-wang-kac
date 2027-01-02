import FengWangKac.BoltzmannLandingCurve

/-! # A stopped exponential inequality on a high pressure interval -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

structure Region (u : ℝ → Velocity → ℝ) (y : Velocity) (s T R κ K B P J M : ℝ) : Prop where
  mass : ∀ t ∈ Icc s T, Mass (u t) κ K
  lower : ∀ t ∈ Icc s T, 1+2^κ*(K*(J^4)^κ+P) ≤ 1+pressure (u t) R κ y
  upper : ∀ t ∈ Icc s T, 1+pressure (u t) R κ y ≤ B*P
  bound : ∀ t ∈ Icc s T, guard (u t) y R ≤ M

theorem Fit.flow (h : Fit n l D G ν₀ J Q A)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hr : 0 < r) (hR : R = A*(J*r)) (hs : 0 ≤ s)
    (hP : High γ G ν₀ κ K J A P) (hB : 1 ≤ B)
    (hX : Margin l D G ν₀ κ B X) (hM : 0 < M)
    (hw : Region u y s T R κ K B P J M) :
    let Y := curve u y n (Q*r) r R (factor l D ν₀ J)
    ∀ᵐ t ∂volume.restrict (Ioc s T), X/J^2*M ≤ Y t →
      deriv Y t + velocity l ν₀ P J r * Y t ≤ 0 := by
  intro Y
  obtain ⟨hj,hq,ha⟩ := h.pos
  have h₁ := mul_pos hq hr
  have hR₀ : 0 < R := by rw [hR]; positivity
  have hn : 1 ≤ n := le_trans (by decide) h.power
  have hi : Ioc s T ⊆ Ioi (0:ℝ) := fun _ ht => hs.trans_lt ht.1
  have hF := factor_pos hb.lower_pos hb.upper_pos hj ν₀
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono hi le_rfl) (evolution_ae hl hb hν h₁ hr hn y),
    ae_restrict_of_ae (evolution_lip hl h₁ hr hn y).ae_differentiableWithinAt_of_mem_real]
    with t ht hz hd
  intro ht'
  obtain ⟨x,hx,hx'⟩ := hz
  have ht₀ : 0 < t := hi ht
  have ht₁ := Ioc_subset_Icc_self ht
  have hm := hw.mass t ht₁
  have h₂ : Y t ≤ evolution n (Q*r) r y u t := curve_le hm.density hF.le
  have h₃ : evolution n (Q*r) r y u t = focused n (Q*r) r y (u t) x := hx.eq
  have h₄ := (ht'.trans h₂).trans_eq h₃
  have hp := h.locate hm.density hr hR (hw.bound t ht₁) hM hX h₄
  have h₅ := surplus hm hk hr (by linarith [(h.radii hr hR).2.2.2])
    hp.outer (by linarith [hp.center]) (hw.lower t ht₁)
  have h₆ := h.toScales.damping hb hg S.soft hk he hν hm hr ha hR hp hx hP
    ((le_add_of_nonneg_left zero_le_one).trans (hw.upper t ht₁)) h₅ (hw.bound t ht₁)
    hB hX h₄ (CapMass.test_int hl hb hν ht₀.le hr x) (CapMass.test_int hl hb hν ht₀.le hR₀ y)
  have hv := (hd (mem_Ici.mpr ht₀.le)).differentiableAt (Ici_mem_nhds ht₀)
  have h₇ := hv.hasDerivAt.sub ((probe_has hl hb hν hR₀ ht₀ y).const_mul (factor l D ν₀ J))
  have h₈ : deriv Y t = _ := h₇.deriv
  rw [h₈,hx']
  have hh := damp_pos hb.lower_pos ν₀
  have h₀ := hP.pos
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h₂.trans_eq h₃)
    (by unfold velocity; positivity))).trans h₆

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
