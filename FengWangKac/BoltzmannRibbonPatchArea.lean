import FengWangKac.BoltzmannRibbonPatchAverage

/-! # Quadratic angular return probability in a grazing band -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

theorem area (hb : PowerAngles b β ν₀ (π/2) l D) (hs : 0 < s) (hu : 2*s ≤ 1)
    (hd : 0 < d) (hr : 0 < r)
    (ha : ∀ σ ∈ S₁, bend e σ ∈ arc s d r B)
    (hw : ∀ σ ∈ S₁, ∀ e' ∈ S₁, ‖(σ:Velocity)-(e':Velocity)‖ ≤ 4*r/d) :
    rays b e S₁ ≤ ENNReal.ofReal (D*s^(-1-ν₀)*(32*r/d)*(16*r/d/s)) := by
  have hD := hb.upper_pos
  rcases S₁.eq_empty_or_nonempty with h|⟨e',he'⟩
  · rw [h,measure_empty]; exact zero_le _
  have h₁ := average (e := e) (e₁' := e') (arc_meas s d r B) hs hu (ha _ he').1 b (4*r/d)
  have h₂ := (rays_bounds hb pole hs (arc_meas s d r B)
    (fun t ht => ⟨ht.1.1.le,ht.1.2.trans (hu.trans (by linarith [two_le_pi]))⟩)).2
  have h₃ : volume (arc s d r B) ≤ ENNReal.ofReal (32*r/d) :=
    (ENNReal.ofReal_toReal (measure_ne_top_of_subset inter_subset_left
      measure_Ioc_lt_top.ne)).symm.trans_le (ENNReal.ofReal_le_ofReal (arc_length hs hu hd hr B))
  have h₄ := h₁.trans (mul_le_mul_left' (h₂.trans (mul_le_mul_left' h₃ _)) _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D*s^(-1-ν₀)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(4*r/d)),
    show 2*(4*r/d)*(D*s^(-1-ν₀)*(32*r/d)) =
      D*s^(-1-ν₀)*(32*r/d)*(16*r/d/s)*(s/2) by field_simp; ring,
    ENNReal.ofReal_mul (by positivity)] at h₄
  exact (measure_mono (t := patch (arc s d r B) e e' (4*r/d))
    (fun σ hσ => ⟨ha σ hσ,hw σ hσ e' he'⟩)).trans
    ((ENNReal.mul_le_mul_right (ENNReal.ofReal_pos.mpr (half_pos hs)).ne'
      ENNReal.ofReal_ne_top).mp h₄)

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
