import FengWangKac.BoltzmannHSEcsWide

/-! # A two-scale freezing bound for localized maxima -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Kato
namespace InteriorTrace
open Frozen

variable {F₀ : Velocity → ℝ} {Q N₀ B₀ R₀' H₀ θ₀ ξ₀ ν V E E₀ F₁ G₀ U₀ : ℝ}
theorem error (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hν : 0 < ν₀) (hγ : VerySoft γ) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hQ : 1 ≤ Q)
    (hm : (∫ v in closedBall x (8*A*r), f v) ≤ B*(8*A)^3*E)
    (hc : ∀ y, ‖y-x‖ ≤ 2*Q*r → (∫ v in closedBall y (16*r), f v) ≤ B*16^3*E)
    (hu : ∀ y, (∫ v in closedBall y (16*r), f v) ≤ B*16^3*U)
    (hA : 2 ≤ A) (hL : 16*A ≤ L) (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (unrestricted b γ ψ f x w - grazing b γ (A*r/‖x-w‖) ψ f x w) ≤
      (variationCost B G A L ν₀ * E + 128*(B*16^3*U)*G*Q^(-ν₀)) * ‖x-w‖^(γ+ν₀) := by
  have ha : 1 ≤ A := by linarith
  have hr := hp.radius
  have h₀ : 16*A*r ≤ ‖x-w‖ := (mul_le_mul_of_nonneg_right hL hr.le).trans hd
  have h₁ : 32*r ≤ ‖x-w‖ := by nlinarith
  have h₂ : γ ∈ Icc (-3:ℝ) 0 := ⟨hγ.1.le,by linarith [hγ.2]⟩
  have hd' : 0 < ‖x-w‖ := by linarith
  have hs : 0 < A*r/‖x-w‖ := by positivity
  have he := Frozen.freeze hb hf hp h₂ ha h₀ hm
  have ht : 0 < Q*r/‖x-w‖ := by positivity
  have hh := wide_rate hb hf hp h₁ h₂ hs ht (fun y => hc y ∘ (fun hv => hv.trans_eq
    (by field_simp))) hu
  have hi := from_abs (hf.measurable.mul
    (((major_part b _).measurable hp γ x).comp (measurable_id.prodMk measurable_const)))
    hh.integrable
  have hj := (le_abs_self _).trans (abs_integral_le_integral_abs.trans hh.le)
  have he' := far_scales hν hB hb.size hE hr ha hL hd γ
  unfold unrestricted
  simp_rw [fun p => split_effect hb hp γ (A*r/‖x-w‖) x p,mul_add]
  simp only [Function.comp_def,id_eq] at hi
  rw [integral_add he.1 hi,add_sub_right_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add he.2 hj)
    (Real.rpow_nonneg hr.le ν₀)).trans ?_
  rw [← add_assoc,mul_add,add_mul]
  refine add_le_add he' (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) hd'.le,Real.mul_rpow (by positivity) hr.le,
    Real.rpow_neg hr.le,Real.rpow_neg hd'.le,Real.rpow_add hd']
  field_simp

end InteriorTrace
end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
