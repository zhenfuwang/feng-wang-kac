import FengWangKac.BoltzmannAdaptiveStrip

/-! # Backward recovery at the coarser scale -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

theorem recover_rate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hH : Tilt n H) (hn : 1 ≤ n)
    (hw : Parameters n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q)
    (ha : 0 < a) (hs : 0 ≤ s) (hm : ∀ z ∈ Icc s t, Growth (u z) κ M a) (hp : M ≤ P)
    (h : Strip u κ P Q R a y s t) :
    ∀ᵐ z ∂volume.restrict (Ioc s t), ε*a^κ ≤ evolution n (Q*a) a y u z →
      -deriv (evolution n (Q*a) a y u) z ≤ Kato.fee γ ν₀ G H P / a^ν₀ *
        evolution n (Q*a) a y u z := by
  have hq := mul_pos (zero_lt_one.trans_le hw.geometry.wide) ha
  have hsub : Ioc s t ⊆ Ioi (0:ℝ) := fun _ ht => hs.trans_lt ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono
    (Measure.restrict_mono hsub le_rfl)
    (evolution_ae hl hb hν hq ha hn y)] with z hz hh
  obtain ⟨x,hx,hx'⟩ := hh
  have hz' := Ioc_subset_Icc_self hz
  have hf := hm z hz'
  have hv : evolution n (Q*a) a y u z = focused n (Q*a) a y (u z) x := hx.eq
  intro hε
  rw [hv] at hε
  have hd := hw.position hf.density ha ((hf.above (le_mul_of_one_le_left ha.le
    hw.geometry.radius)).envelope ha hw.geometry.radius hp x) hε
  have h₁ := lower S.soft hg hν hf.density hk he hH ha
    (le_mul_of_one_le_left ha.le hw.geometry.wide) hx
    (CapMass.test_int hl hb hν (hs.trans hz.1.le) ha x)
  have hf' := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans hH.size) zero_le_one ν₀
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h z hz' x hd) hf') (CapMass.cap_nonneg hf.density _ _))
  have h₃ : Kato.fee γ ν₀ G H 1 * P = Kato.fee γ ν₀ G H P := by
    unfold Kato.fee
    ring
  rw [h₃] at h₂
  rw [hx',hv,focused,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (shade_pos hq n x y).le]

theorem recover (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hH : Tilt n H) (hn : 1 ≤ n)
    (hw : Parameters n κ ν₀ N H C G c₀ P Y δ d ε R K A L Q)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : t-s = δ*a^ν₀)
    (hm : ∀ z ∈ Icc s t, Growth (u z) κ M a) (hM : 1 ≤ M)
    (h₀ : LocalBounds κ ν₀ γ G H M B τ B₀ P δ Q R α) (h : Strip u κ P Q R a y s t)
    (hh : maximum n (Q*a) a y (u t) ≤ ε*a^κ) :
    ∀ z ∈ Icc s t, maximum n (Q*a) a y (u z) ≤ 2*(ε*a^κ) := by
  have ht := h₀.positive
  have hq := mul_pos (zero_lt_one.trans_le hw.geometry.wide) ha
  have hd := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans hH.size) ((zero_le_one.trans hM).trans h₀.mass) ν₀
  have hε := hw.positive
  have hv := (evolution_lip hl hq ha hn y).mono
    (show Icc s t ⊆ Ici 0 from fun _ ht' => hs.trans ht'.1)
  have hs' : s ≤ t := sub_nonneg.mp (by rw [hst]; positivity)
  refine backward hs' hv (by positivity)
    (by positivity) ?_ (recover_rate hl hb hg hν hk he hH hn hw ha hs hm h₀.mass h) hh
  rw [hst]
  convert h₀.slow using 1
  field_simp

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
