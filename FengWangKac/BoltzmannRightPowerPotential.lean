import FengWangKac.BoltzmannRightPowerDini
import FengWangKac.BoltzmannSeedWeightJoint

/-! # A necessary right integral test at the density potential endpoint -/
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
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

open Fisher.LocalCap.Nested.Endpoint.Polynomial

theorem mass_of_inverse (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < α)
    (h : ∀ᵐ t ∂volume.restrict (Ioc s (s+τ)), Inverse (u t) α k (Z₁ t)) :
    Mass u s τ α Z₁ := by
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  intro i
  have hf := hl.density _ (hs.trans ht'.1.le)
  exact peak_le ((ht.budget hf ha (radius_pos i)).cap hf ha (radius_pos i) le_rfl)

def Physical (u : ℝ → Velocity → ℝ) (s d α : ℝ) (Z : ℝ → ℝ) :=
  ∀ᵐ t ∂volume.restrict (Ioc s (s+d)), ∀ x,
    Expected volume (fun v => u t v * ‖v-x‖^(-α)) (Z t)

theorem Physical.mass (h : Physical u s τ α Z₁) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ha : 0 < α) : Mass u s τ α Z₁ := by
  refine mass_of_inverse (k := 0) hl hs ha ?_
  filter_upwards [h] with t ht
  intro x
  have he : Interior.kernel (Relaxation.weight 0 (u t)) x α =
      fun v => u t v * ‖v-x‖^(-α) := by
    funext v
    simp only [Interior.kernel,Relaxation.weight,pow_zero,one_mul]
  rw [he]
  exact ht x

theorem potential (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hσ : 0 < -2-γ-ν₀) (hσ' : -2-γ-ν₀ ≤ ν₀) :
    ∃ p > (0:ℝ), ∀ τ > (0:ℝ), ∃ c > (0:ℝ), ∀ s > (0:ℝ), ¬ LocallyBounded u s →
      ∀ᶠ n : ℕ in atTop, ∀ Z : ℝ → ℝ, (∀ t, 0 ≤ Z t) → IntegrableOn Z (Ioc s (s+τ)) →
        Physical u s τ (2+ν₀) Z → c*(n:ℝ)^p < integral s τ ((-2-γ-ν₀)/ν₀) n Z := by
  let q := (-2-γ-ν₀)/ν₀
  have hν := hb.exponent.1
  have hq : q ∈ Ioc (0:ℝ) 1 := ⟨div_pos hσ hν,(div_le_one hν).mpr hσ'⟩
  have he : -(γ+ν₀)+ν₀-ν₀*q = 2+ν₀ := by
    unfold q
    rw [mul_div_cancel₀ _ hν.ne']
    ring
  obtain ⟨p,hp,h⟩ := RightPower.divergence hl hb rfl (by linarith) hq
  refine ⟨p,hp,fun τ hτ => ?_⟩
  obtain ⟨c,hc,h⟩ := h τ hτ
  refine ⟨c,hc,fun s hs hh => ?_⟩
  filter_upwards [h s hs hh] with n hn
  intro Z hz hi hw
  refine hn Z hz hi ?_
  rw [he]
  exact hw.mass hl hs.le (by positivity)

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
