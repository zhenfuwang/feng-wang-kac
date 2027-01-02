import FengWangKac.BoltzmannSeedFloorAngles
import FengWangKac.BoltzmannSeedFloorComparison

/-! # From a uniform gain on a translated ball to a positive lower profile -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

theorem ramp (hu : LogSolution b γ u T c C a A L)
    (hb : Bounds b B l ν₀) (hγ : VerySoft γ)
    (hG : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hR : 0 < R)
    (hm : 0 ≤ m) (hδ : 0 < δ) (hη : 0 < η) (he : η ≤ 1/4) (hr : 0 ≤ r)
    (hcost : m/δ + charge B K*(m*curvature R) < angularDensity l ν₀ * η * r / 4)
    (hg : ∀ x ∈ Icc s T, ∀ w, ‖w-y‖ < R → ∀ d ∈ Icc 0 (m*curvature R), Gain γ (u x) w d η r)
    (ht : t ∈ Icc (s+δ) T) (v : Velocity) : m * Spread.cap R (v-y) ≤ u t v := by
  obtain ⟨_,_,_,_,hp,_⟩ := hb.power
  have hs' : s ≤ t-δ := by linarith [ht.1]
  have ht' : t ∈ Icc (0:ℝ) T := ⟨by linarith,ht.2⟩
  let H := fun x : ℝ => m/δ * (x-(t-δ))
  have hh : H t = m := by
    unfold H
    rw [sub_sub_cancel,div_mul_cancel₀ m hδ.ne']
  have hi (x) (hx : x ∈ Icc (t-δ) t) : H x ∈ Icc (0:ℝ) m :=
    ⟨mul_nonneg (div_nonneg hm hδ.le) (sub_nonneg.mpr hx.1),
      (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 (le_refl _)) (div_nonneg hm hδ.le)).trans_eq hh⟩
  rw [← hh]
  suffices h : H t * Spread.cap R (v-y) ≤ u t v + 0*t by simpa using h
  refine centered (y := y) (H := H) (restrict_solution hu ht') hp.folded hγ
    (hs.trans hs') (by linarith) hR (div_nonneg hm hδ.le) le_rfl
    (fun x => ?_) (fun _ hx => (hi _ hx).1) (fun z => ?_) ?_ v
  · simpa using (((hasDerivAt_id' x).sub_const (t-δ)).const_mul (m/δ))
  · simpa [H] using ((hu.slice _ ⟨hs.trans hs',by linarith [ht.2]⟩).density.pos z).le
  intro x hx w hw hc
  have hx' : x ∈ Icc s T := ⟨hs'.trans hx.1,hx.2.trans ht.2⟩
  have hx'' : x ∈ Icc (0:ℝ) T := ⟨hs.trans hx'.1,hx'.2⟩
  have hf := hu.slice x hx''
  have hd : Density (u x) := ⟨hf.continuous.measurable,fun z => (hf.density.pos z).le,
    hf.density.integrable,hf.density.mass⟩
  have hcur := zero_le_one.trans (curvature_one R)
  have he' := mul_le_mul_of_nonneg_right (hi _ hx).2 hcur
  have ho := zone_gain hc hf hp.folded hγ hd (hG x hx'') hK (hb.lower hη he) hr
    (hg x hx' w hw _ ⟨mul_nonneg (hi _ hx).1 hcur,he'⟩)
  linarith only [hcost,ho,mul_le_mul_of_nonneg_left he' (fee_pos b hK).le,
    mul_le_mul_of_nonneg_right (hb.fee_le hK) (mul_nonneg hm hcur)]

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
