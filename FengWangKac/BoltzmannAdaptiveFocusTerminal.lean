import FengWangKac.BoltzmannAdaptiveFocusTuning
import FengWangKac.BoltzmannAdaptiveFocusTemporal

/-! # High pressure rules out a large cap at the end of the time window -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

open RibbonPatch

theorem terminal {F' : Set ℝ}
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hs : 0 ≤ s) (hm : ∀ z ∈ Icc s T, Mass (u z) κ K)
    (hw : Window u κ ν₀ τ B s T) (hB : 1 ≤ B)
    (hr : 0 < r) (hu : 16^6*r ≤ 1)
    (hε : 0 < ε) (hn : 1 ≤ n) (hC : Slope n C) (h₀ : Tilt n H)
    (hcost : cost γ G H (16^6) C K κ (ν₀/6) (2^κ*B+1) ≤ W) (hW : 0 ≤ W)
    (hd : 0 < d) (hd' : d ≤ τ) (hd'' : W*d ≤ ε)
    (hc : Margin l D ν₀ G ε δ η J ξ)
    (h : Wide G (C*K) K ν₀ J ξ A L Q c)
    (ht : t ≤ T) (ha : s ≤ s₀) (ht' : t-s₀ = d*r^ν₀)
    (hF : MeasurableSet F') (hF' : F' ⊆ Ioo s₀ t)
    (hμ : 0 < μ) (hsize : μ*r^ν₀ ≤ volume.real F')
    (hlev : ∀ a ∈ F', Level (u a) κ δ η J r)
    (hN : N = (W*d+K)/μ)
    (hready : Ready γ G H L K c N ε B κ ν₀ Q Z) (hZ : Z^ν₀ = 1+pressure (u t) r κ y) :
    sample (CapMass.cap r) (u t) y ≤ 2*ε*r^κ := by
  obtain ⟨hz,hq,hQ,h₁,h₂⟩ := hready
  have hz' : 0 < Z := by linarith
  have hat : s₀ ≤ t := sub_nonneg.mp (by rw [ht']; positivity)
  have hi := hm s₀ ⟨ha,hat.trans ht⟩
  have hK := hi.pos
  have hN' : 0 < N := by rw [hN]; positivity
  have hq' : 0 < Z^3*r := by positivity
  have hlip := (evolution_lip hl hq' hr hn y).mono
    (show Icc s₀ t ⊆ Ici 0 from fun _ h => (hs.trans ha).trans h.1)
  have hcomp := hw s₀ t ha ht r hr (ht'.trans_le
    (mul_le_mul_of_nonneg_right hd' (Real.rpow_nonneg hr.le ν₀))) y
  refine (centered (hm t ⟨ha.trans hat,ht⟩).density hq' hr hn y).trans
    (AdaptiveFocus.exclude hd hr hW hd'' hK hε hμ hN ht' hlip hF hF' hsize
      (hi.localized hq' hr hn y) ?_)
  have hsub : Ioc s₀ t ⊆ Ioi (0:ℝ) := fun _ hz => (hs.trans ha).trans_lt hz.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono hsub le_rfl)
    (evolution_ae hl hb hν hq' hr hn y)] with z hzt hpeak
  obtain ⟨x,hx,hx'⟩ := hpeak
  have hzt' := Ioc_subset_Icc_self hzt
  have ht₀ := right_mem_Icc.mpr hat
  have hv := hcomp z hzt' t ht₀
  have hv' := hcomp t ht₀ z hzt'
  rw [← hZ] at hv hv'
  intro high
  have hh := point hb hg hν S.soft hk he (hm z ⟨ha.trans hzt.1.le,hzt.2.trans ht⟩)
    hr hu hε hN' hB hz hq hn hC h₀ hcost hW hc h hQ h₁ h₂ hv hv' hx
    (CapMass.test_int hl hb hν ((hs.trans ha).trans hzt.1.le) hr x) high
  rw [hx']
  exact ⟨hh.1,fun hz => hh.2 (hlev z hz)⟩

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
