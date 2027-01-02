import FengWangKac.BoltzmannFisherRateFrequency
import FengWangKac.BoltzmannAdaptiveFocusTerminal

/-! # A uniform pressure bound at high caps with intermittent control of plates -/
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
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

open RibbonPatch

theorem Frequency.high (hw : Frequency u s T κ ν₀)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hs : 0 ≤ s) (hτ : s < τ) (hK : 1 ≤ K)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hε : 0 < ε) :
    ∃ U ≥ (0:ℝ), ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, ∀ y,
      ε*r^κ < sample (CapMass.cap r) (u t) y → pressure (u t) r κ y ≤ U := by
  have hν := hb.exponent.1
  have hu : κ ≤ 3 := by linarith [S.soft.1]
  have hν' : ν₀ < 1 := by linarith [S.soft.1]
  have hk' : 0 < κ := by linarith
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν'
  obtain ⟨τ₀,B,hτ₀,hB,hwin⟩ := CriticalBand.window hl hb hg hν' hk hu he hs hK hm
  obtain ⟨C,hC⟩ := slope_exists 3
  obtain ⟨H,hH⟩ := tilt 3
  let W := max 1 (AdaptiveFocus.cost γ G H (16^6) C K κ (ν₀/6) (2^κ*B+1))
  have hW : 0 < W := one_pos.trans_le (le_max_left _ _)
  let d := min τ₀ (ε/2/W)
  have hd : 0 < d := lt_min hτ₀ (by positivity)
  have hd' : W*d ≤ ε/2 := (le_div_iff₀' hW).mp (min_le_right _ _)
  obtain ⟨δ,η,J,ξ,hc,hlev⟩ := FisherRate.prepare hb hg (half_pos hε) hd hw
  obtain ⟨A,L,Q,c,h⟩ := wide_scales hν hc.ratio hc.discount G (C*K) K
  obtain ⟨μ,hμ,a₀,ha₀,hfreq⟩ := hlev
  obtain ⟨U,hU,hready⟩ := AdaptiveFocus.tune hν γ G H L K c ((W*d+K)/μ) (ε/2) B κ Q
  obtain ⟨a,ha,hsmall,htime⟩ := ((show ∀ᶠ r in 𝓝[>] 0, r ∈ Ioc 0 a₀ from Ioc_mem_nhdsGT ha₀).and
    ((small_cost one_pos one_pos (16^6)).and
      (small_cost hν (sub_pos.mpr hτ) d))).exists
  rw [Real.rpow_one] at hsmall
  refine ⟨U,hU,a,ha.1,?_⟩
  intro t ht r hr y hy
  by_contra! hp
  obtain ⟨Z,hZ,hz⟩ := hready _ hp
  have hs₀ : s ≤ t-d*r^ν₀ := by
    linarith only [ht.1,(mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.1.le hr.2 hν.le) hd.le).trans htime]
  obtain ⟨F,hF,hF',hsize,hgood⟩ := hfreq _ ⟨hr.1,hr.2.trans ha.2⟩ t ht.2 hs₀
  have hcap := AdaptiveFocus.terminal hl hb hg hν' hk' he hs hm hwin hB hr.1
    (by linarith [hr.2]) (half_pos hε) (by norm_num : 1 ≤ 3) hC hH
    (le_max_right _ _) hW.le hd (min_le_left _ _) hd' hc h ht.2 hs₀
    (sub_sub_cancel _ _) hF hF' hμ hsize hgood rfl hZ hz
  linarith only [hy,hcap]

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
