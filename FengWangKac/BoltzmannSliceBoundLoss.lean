import FengWangKac.BoltzmannRenewalSimultaneous
import FengWangKac.BoltzmannCapMassCriterion

/-! # Uniform frequency bounds for approximating collision kernels -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

open Morrey

theorem loss_estimate (hγ' : VerySoft γ') (hγ : VerySoft γ) (hle : γ ≤ γ') (he : γ + κ = -ν₀) (hν : 0 < ν₀)
    (hf : PositiveDensity f) (hc : Continuous f) (hs : 0 < s₀) (hη : 0 ≤ η)
    (hm : ∀ t, 0 < t → t ≤ s₀ → Morrey.mass v t f ≤ η*t^κ)
    (hr : 0 < r) (hM : ∀ w, f w ≤ M) :
    loss γ' f v ≤ 1 + (M*r^γ * (r^3 * Morrey.price γ) + Morrey.shells κ ν₀ * η * r^(-ν₀) + (s₀/2)^γ) := by
  have h₁ : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (s₀/2/r) (by norm_num : (1:ℝ)<2)
  have hp := (hf.pos v).trans_le (hM _)
  have hi := Morrey.sum hγ he hν hf hc hs hη hm hr ((div_lt_iff₀ hr).mp hn).le
    ((scaled_price hγ hr).scale (by positivity : 0 ≤ M*r^γ))
    (fun _ => mul_nonneg (by positivity) (localPower_nonneg _ _))
    (fun z hz => local_loss hr (hM _) hz γ)
  refine (spinLaw_expected γ' 0 (hc.measurable.comp (measurable_const.sub measurable_id))
    (powerLaw_expected.mpr ((h₁.add hi).mono ((measurable_id.norm.pow_const γ').mul
      (hc.measurable.comp (measurable_const.sub measurable_id)))
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le)
      (fun z => ?_)))).le
  have hx := mul_le_mul_of_nonneg_right (power_order hγ' hγ hle z) (hf.pos (v-z)).le
  rwa [add_mul,one_mul] at hx

theorem parameters (hν : 0 < ν₀) (hl : 0 < l) (hR : 0 < R) (hY : 0 < Y) (γ κ : ℝ) :
    ∃ d ε, 0 < d ∧ 0 < ε ∧ 64*R*span R^3*ε ≤ d ∧
    4*Y*(d*Morrey.price γ + Morrey.shells κ ν₀*ε) ≤ bandCost l 1 ν₀*damping R := by
  have ha := mul_pos (bandCost_pos hl zero_lt_one ν₀) (damping_pos hR)
  have hc := Morrey.price_nonneg γ
  have hs := shells_pos κ hν
  have hp := lt_of_lt_of_le zero_lt_one (span_one hR)
  let d := (bandCost l 1 ν₀*damping R)/(4*Y*(Morrey.price γ + Morrey.shells κ ν₀))
  have hd : 0 < d := by unfold d; positivity
  let ε := min d (d/(64*R*span R^3))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨d,ε,hd,hε,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show ε ≤ d from min_le_left _ _) hs.le))
      (by positivity : 0 ≤ 4*Y)).trans_eq
    have hi : d*(4*Y*(Morrey.price γ+Morrey.shells κ ν₀)) = bandCost l 1 ν₀*damping R :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hi]

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
