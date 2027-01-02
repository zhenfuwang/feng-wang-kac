import FengWangKac.BoltzmannLandingFit

/-! # A Lipschitz difference of a focused peak and a coarse mass observable -/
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

def curve (u : ℝ → Velocity → ℝ) (y : Velocity) (n : ℕ) (a r R F t : ℝ) :=
  evolution n a r y u t - F * probeTime u y R t

theorem curve_le (hf : Density (u t)) (hF : 0 ≤ F) :
    curve u y n a r R F t ≤ evolution n a r y u t :=
  sub_le_self _ (mul_nonneg hF (CapMass.cap_nonneg hf _ _))

theorem curve_lip (hl : S.Limit φ u) (ha : 0 < a) (hr : 0 < r) (hR : 0 < R)
    (hn : 1 ≤ n) (hF : 0 ≤ F) (hF' : F ≤ 1) (y : Velocity) :
    LipschitzOnWith ⟨2*S.modulus,by have := S.modulus_pos; positivity⟩
      (curve u y n a r R F) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have h₁ := (evolution_lip hl ha hr hn y).dist_le_mul s hs t ht
  have h₂ := (probe_lip hl hR y).dist_le_mul s hs t ht
  rw [Real.dist_eq] at h₁ h₂ ⊢
  unfold curve
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hF]
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) hF').trans h₂)).trans_eq
    (by simp only [NNReal.coe_mk]; ring)

theorem curve_bound (hl : S.Limit φ u) (ha : 0 < a) (hr : 0 < r) (hR : 0 < R)
    (hn : 1 ≤ n) (hF : 0 ≤ F) (hF' : F ≤ 1) (ht : 0 ≤ t) (y : Velocity) :
    |curve u y n a r R F t| ≤ 1 := by
  have hf := hl.density t ht
  refine abs_le.mpr ⟨?_,(curve_le hf hF).trans ((le_abs_self _).trans
    (evolution_bound hl ha hr hn ht y))⟩
  have h₁ : 0 ≤ evolution n a r y u t :=
    (CapMass.cap_nonneg hf r y).trans (centered hf ha hr hn y)
  have h₂ : F * probeTime u y R t ≤ 1 :=
    (mul_le_of_le_one_left (CapMass.cap_nonneg hf _ _) hF').trans
      ((le_abs_self _).trans (sample_unit hf (probe_cap hR) y))
  unfold curve
  linarith only [h₁,h₂]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
