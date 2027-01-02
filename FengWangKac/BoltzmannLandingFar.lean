import FengWangKac.BoltzmannLandingPartner

/-! # Integration over all distant partners with the larger cap as a fixed control -/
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

def excess (b : Angular) (γ G ν₀ κ K J r R : ℝ) (f : Velocity → ℝ) (y : Velocity) :=
  CapMass.motion b γ f y R + rate γ G ν₀ κ K R (J*r) (pressure f R κ y)*mass f y R

theorem Scales.far (h : Scales n l G ν₀ J Q)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : Mass f κ K) (hr : 0 < r) (hp : Position x y J r R) (hx : Peak n (Q*r) r y f x)
    (hE : E = sample (CapMass.cap r) f x) (hM : M = mass f y R)
    (hi : Integrable (test f x r) (full b γ).law)
    (ht : Integrable (test f y R) (full b γ).law) :
    (J*r)^ν₀*CapMass.drift b γ f x r (localPairs x (J^4) r)ᶜ ≤
      (netCost D G ν₀/J^2*M - damp l ν₀*E)*(∫ w, outer f x κ (J^4*r) w) +
      (J*r)^ν₀*factor l D ν₀ J * excess b γ G ν₀ κ K J r R f y := by
  have hJ : 0 < J := by linarith [h.large]
  have hj := mul_pos hJ hr
  have hR : 0 < R := by linarith only [hp.width,hj]
  have hs : J*r ≤ R := by linarith only [hp.width,hj]
  have hi' := outer_int hi
  have hf := hm.density
  have h₁ := potential_int hf (by positivity : 0 < J^4*r)
    (by linarith : γ+ν₀ ≤ 0) x
  have h₂ := bill_expected hg hγ hk he hν hR hj hm ht
  let F := bill b γ G ν₀ κ f y R (J*r)
  let Z := netCost D G ν₀/J^2*M - damp l ν₀*E
  let P := (J*r)^ν₀*factor l D ν₀ J
  have hP := mul_pos (Real.rpow_pos_of_pos hj ν₀) (factor_pos hb.lower_pos hb.upper_pos hJ ν₀)
  have hF : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact h₂.integrable
  have hh := secondary_int hi
  rw [Measure.volume_eq_prod] at hh
  rw [far_eq hi (J^4)]
  unfold CapMass.test
  rw [Frozen.outer_eq hi,← integral_const_mul]
  refine (integral_mono_ae (hi'.integrableOn.const_mul _)
    ((h₁.const_mul Z).add (hF.integral_prod_right.integrableOn.const_mul P)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
      ae_restrict_of_ae hh.prod_left_ae,ae_restrict_of_ae hF.prod_left_ae] with w hw hw' hw''
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hw
    exact h.partner hb hg hγ hk he hf hr hp hx hE hM hw.le hw' hw''
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul _) (hF.integral_prod_right.integrableOn.const_mul _),
    integral_const_mul,integral_const_mul,CapMass.outer_eq he]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hP.le)
  refine (setIntegral_le_integral hF.integral_prod_right (ae_of_all _ fun w =>
    integral_nonneg fun v => bill_nonneg hg hγ hk he hR hj hs hf y (v,w))).trans ?_
  rw [← integral_prod_symm _ hF,← Measure.volume_eq_prod]
  exact h₂.le

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
