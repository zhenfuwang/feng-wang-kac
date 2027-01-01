import FengWangKac.BoltzmannAdaptiveAdvance
import FengWangKac.BoltzmannAdaptiveCoarse

/-! # From temporal excess to critical Morrey estimates on terminal parabolic cones -/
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

def Cone (u : ℝ → Velocity → ℝ) (κ ν₀ T K : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∀ t ∈ Icc (0:ℝ) T, T-t ≤ r^ν₀/4 → Growth (u t) κ K r

theorem Seed.caps (h : Seed u κ ν₀ T (cost γ ν₀ κ G H C) a₀ K ρ m)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hu : κ ≤ 3) (he : κ = -(γ+ν₀))
    (hC : Slope n C) (hH : Tilt n H) (hn : 1 ≤ n) (i : ℕ) :
    Caps u κ ν₀ T a₀ K m i := by
  have hk : 0 < κ := by linarith [S.soft.2]
  induction i with
  | zero =>
    intro r _ ha t ht _
    rw [pow_zero,one_mul] at ha
    exact h.large hk (hl.density _ ht.1) ha
  | succ i ih =>
    intro r hr ha t ht ht' y
    rcases le_total a₀ r with h₀|h₀
    · exact h.large hk (hl.density _ ht.1) h₀ y
    refine h.advance hl hb hg hν hu he hC hH hn ⟨hr,h₀⟩ ht.2 ht' ?_ y
    intro z hz
    have hm := h.scale.1
    rw [Real.mul_rpow hm.le hr.le] at ht'
    have hw : T-z ≤ m^ν₀*r^ν₀/2 := by
      linarith only [ht',hz.1,mul_le_mul_of_nonneg_right h.small (Real.rpow_nonneg hr.le ν₀)]
    have hz' : 0 ≤ z := by
      linarith only [hw,(Real.rpow_le_rpow hr.le h₀ hb.exponent.1.le).trans h.time,
        Real.rpow_nonneg hr.le ν₀,mul_le_of_le_one_left (Real.rpow_nonneg hr.le ν₀)
          (Real.rpow_le_one hm.le h.scale.2 hb.exponent.1.le)]
    refine ih.above (hl.density _ hz') hu hb.exponent.1 h.height hm hr ha
      ⟨hz',hz.2.trans ht.2⟩ ?_
    rw [Real.mul_rpow hm.le (by positivity),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
    linarith only [ht',hz.1,mul_le_mul_of_nonneg_right h.width
      (Real.rpow_nonneg hr.le ν₀)]

theorem Averages.cone (h : Averages u κ ν₀ T X r₀) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hu : κ ≤ 3) (he : κ = -(γ+ν₀)) (hT : 0 < T) :
    ∃ K, 1 ≤ K ∧ Cone u κ ν₀ T K := by
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨H,hH⟩ := tilt 3
  obtain ⟨C,hC⟩ := slope_exists 3
  have hk : 0 < κ := by linarith [S.soft.2]
  obtain ⟨a,K,ρ,m,hs⟩ := h.seed hb.exponent.1 hT hk
    (cost_pos S.soft hb.exponent.1 hg.size hC.size H κ)
  have hm := hs.scale.1
  have hm' := (one_le_inv₀ hm).mpr hs.scale.2
  refine ⟨16*K*(m⁻¹)^κ,one_le_mul_of_one_le_of_one_le
    (by linarith [hs.height]) (Real.one_le_rpow hm' hk.le),?_⟩
  intro r hr t ht ht'
  have hr' := div_pos hr hm
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (a/(r/m)) (by norm_num : (1:ℝ) < 2)
  refine Growth.shrink ((hs.caps hl hb hg hν hu he hC hH (by decide) i).above
    (hl.density _ ht.1) hu hb.exponent.1 hs.height hm hr' ?_ ht ?_) hs.scale hr hk
  · exact ((div_lt_iff₀ hr').mp hi).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr'.le)
  · rw [mul_left_comm,mul_div_cancel₀ _ hm.ne']
    exact ht'.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hr.le (by linarith) hb.exponent.1.le) (by norm_num))

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
