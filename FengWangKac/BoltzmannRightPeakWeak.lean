import FengWangKac.BoltzmannRightPeakImprovement

/-! # From one small weak time estimate to a power improvement at the initial slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

def SmallOnRight (A : ℝ) (u : ℝ → Velocity → ℝ) (s ε : ℝ) :=
  ∃ T > s, ∃ Z₁, Witness u A s T ε Z₁

theorem weak_implies (h : WeakPeakAt A u s) (hε : 0 < ε) : SmallOnRight A u s ε := by
  obtain ⟨T,hT,Z₁,hm,hp,ht,hh⟩ := h ε hε
  exact ⟨T,hT,Z₁,hm,hp,ht,hh⟩

theorem Witness.version_of (h : Witness u A s T ε Z₁) (hl : S.Limit φ u) (hs : 0 ≤ s) :
    Witness (version S φ) A s T ε Z₁ := by
  refine ⟨h.meas,h.pos,h.tail,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h.height] with y hy hh
  filter_upwards [version_eq hl (hs.trans hy.1.le),hh] with v hv hv'
  exact hv.trans_le hv'

theorem congr (h : CapMass.Growth f 0 K m) (he : f =ᵐ[volume] g) :
    CapMass.Growth g 0 K m := by
  intro r hr h₀ hu
  have he' : LocalMass.sample (CapMass.cap r) g = LocalMass.sample (CapMass.cap r) f := by
    funext w
    apply integral_congr_ae
    filter_upwards [he] with v hv
    simp only [hv]
  rw [CapMass.peak,he']
  exact h r hr h₀ hu

theorem smallness (P₂ : Powers γ ν₀ A) (b : Angular) (f : Velocity → ℝ) :
    ∃ ε > (0:ℝ), ∃ K > (0:ℝ), ε ≤ K ∧ ε < small^A*K ∧ rate b f P₂*K ≤ 1/4 := by
  have hn := rate_nn b f P₂
  let K := 1/4/(rate b f P₂+1)
  have hK : 0 < K := by unfold K; positivity
  have hc := small_pos
  refine ⟨min K (small^A*K/2),by positivity,K,hK,min_le_left _ _,
    (min_le_right _ _).trans_lt (half_lt_self (by positivity)),?_⟩
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hK.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem improvement (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (f : Velocity → ℝ) :
    ∃ ε > (0:ℝ), ∀ ⦃S : Scheme b γ f⦄ ⦃φ u s⦄, S.Limit φ u → 0 ≤ s →
      SmallOnRight A u s ε → ∃ K, CapMass.Growth (u s) 0 K (2+P₂.p) := by
  obtain ⟨ε,hε,K,hK,he,he',hc⟩ := smallness P₂ b f
  refine ⟨ε,hε,?_⟩
  rintro S φ u s hl hs ⟨T,hT,Z₁,h⟩
  obtain ⟨L,hL⟩ := improve (version_limit hl) (fun _ ht => version_density hl ht)
    P₂ hb (h.version_of hl hs) hs hT hK he he' hc
  exact ⟨L,RightPeak.congr hL (version_eq hl hs)⟩

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
