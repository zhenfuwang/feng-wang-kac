import FengWangKac.BoltzmannRadialTraceLarge

/-! # Near and far relative velocities in the exponential test -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

open Backward

def Far (A δ ε L : ℝ) := ∀ z > L, z^δ ≤ ε*z^A

theorem far_exists (he : 0 < ε) (h : δ < A) : ∃ L > (0:ℝ), Far A δ ε L := by
  have hp := sub_pos.mpr h
  let L := (ε⁻¹)^((A-δ)⁻¹)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,fun z hz => ?_⟩
  have h₁ := Real.rpow_le_rpow hL.le hz.le hp.le
  rw [show L^(A-δ) = ε⁻¹ from Real.rpow_inv_rpow (by positivity) hp.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ he.le
  rw [mul_inv_cancel₀ he.ne'] at h₂
  have h₃ := hL.trans hz
  refine (le_mul_of_one_le_left (by positivity : 0 ≤ z^δ) h₂).trans_eq ?_
  rw [mul_assoc,← rpow_add h₃,sub_add_cancel]

theorem probe_shift (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1)
    (ξ : Velocity) (x : Event) :
    probe ξ r (before x).1 - probe ξ r (after x).1 ≤
      (r⁻¹*speed x.1)^δ * (arccos (cosine x.1 x.2)^δ * probe ξ r x.1.1) := by
  have hh := outgoing_drop hr hd hu ξ x.1 x.2
  rw [deflection,mul_rpow (speed_nonneg _) (arccos_nonneg _)] at hh
  rw [mul_rpow (by positivity) (speed_nonneg _)]
  exact hh.trans_eq (by ring)

theorem far_drop (hf : PositiveDensity f) (hr : 0 < r)
    (hd : 0 < δ) (hu : δ ≤ 1) (h : Far A δ ε L) (ξ : Velocity) (x : Event)
    (hs : L*r < speed x.1) (hx : product f f (after x) ≤ product f f (before x)) :
    (product f f (before x)-product f f (after x)) *
      (probe ξ r (before x).1 - probe ξ r (after x).1) ≤ ε*mixed f ξ r A δ x := by
  have hh := h (r⁻¹*speed x.1) (by rw [inv_mul_eq_div]; exact (lt_div_iff₀ hr).mpr hs)
  have ht := mul_nonneg (rpow_nonneg (arccos_nonneg (cosine x.1 x.2)) δ)
    (probe_pos ξ r x.1.1).le
  have hp : 0 ≤ (r⁻¹*speed x.1)^δ :=
    rpow_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (speed_nonneg _)) _
  refine (mul_le_mul_of_nonneg_left (probe_shift hr hd hu ξ x) (sub_nonneg.mpr hx)).trans ?_
  refine (mul_le_mul (sub_le_self _ (product_pos hf _).le)
    (mul_le_mul_of_nonneg_right hh ht) (mul_nonneg hp ht) (product_pos hf _).le).trans_eq ?_
  unfold RightPeak.mixed before
  ring

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
