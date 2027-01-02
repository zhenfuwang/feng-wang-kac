import FengWangKac.BoltzmannFarDecayCarry
import FengWangKac.BoltzmannAngularWindowDelay

/-! # Contraction across a moving angular time interval -/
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

theorem step (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Gear n κ ν₀ α (CapMass.nearCost γ G) H C G c₀ B Y
      (rate c₀ (l/2) ν₀ Y) ε R K J L Q Z₁ r)
    (hr : 0 < r) (hB₀ : 1 ≤ B) (hα : 6*α = ν₀) (hy : 2+‖y‖ ≤ Y)
    (hs₀ : 0 ≤ s₀) (ht : s₀ ≤ T) (hD : T-s₀ = D₁/2*(R*r)^ν₀)
    (hwait : exp (-(delay c₀ (l/2) ν₀ D₁ Y K R))*remoteSize B R κ ≤ ε)
    (hF : ∀ t ∈ Icc s₀ T, Reservoir (u t) c₀)
    (hB : ∀ t ∈ Icc s₀ T, CapMass.Growth (u t) (R*r) B κ)
    (hh : ∀ t ∈ Icc s₀ T, ∀ z, ‖z-y‖ ≤ 5*(Q*(R*r)) →
      sample (CapMass.cap (R*r)) (u t) z ≤ 2*ε*(R*r)^κ) :
    sample (CapMass.cap r) (u T) y ≤ ε*r^κ := by
  let d := rate c₀ (l/2) ν₀ Y
  have hd : 0 < d := rate_pos hc (half_pos hb.lower_pos) hw.geometry.base _
  have hn' : 1 ≤ n := by omega
  have hK := zero_lt_one.trans_le hw.geometry.band
  have hR := zero_lt_one.trans_le hw.geometry.radius
  have hq' := mul_pos (zero_lt_one.trans_le hw.geometry.wide) hr
  have hε := hw.positive
  have hd' : 0 ≤ speed d K ν₀ r := by unfold speed; positivity
  have hf := hl.density s₀ hs₀
  have h₁ : evolution n (Q*r) r y u s₀ ≤ remoteSize B R κ*r^κ := by
    obtain ⟨x,hx⟩ := peak_exists hf hq' hr hn' y
    rw [evolution,hx.eq]
    exact (focused_le hf hq' _ _ _ _).trans (hw.small hf hr (hB _ (left_mem_Icc.mpr ht)) x)
  have h₂ := evolution_bound_ae hl hb hg hν hk he.ge hc hs h₀ hn hw hr hB₀ hα hy hs₀
    (fun t ht => (reservoir_damping hb hg hν hc (hF t ht) K L r).coercive he B n) hB hh
  have hsub : Icc s₀ T ⊆ Ici 0 := fun t h => hs₀.trans h.1
  refine (centered (hl.density _ (hs₀.trans ht)) hq' hr hn' y).trans
    (CapMass.wait_bound ht ((evolution_lip hl hq' hr hn' y).mono hsub)
      (fun t h => evolution_bound hl hq' hr hn' (hsub h) y) hd' (by positivity) h₂ ?_)
  have h₃ : speed d K ν₀ r*(T-s₀) = delay c₀ (l/2) ν₀ D₁ Y K R := by
    unfold speed delay d
    rw [hD,Real.mul_rpow hR.le hr.le]
    field_simp
  rw [h₃]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hwait (by positivity)

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
