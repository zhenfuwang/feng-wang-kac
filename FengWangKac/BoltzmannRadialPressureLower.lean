import FengWangKac.BoltzmannRadialPressureLayer

/-! # A lower and an upper bound for each unrestricted pressure layer -/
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
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

theorem layer_bounds (hf : Density f) (hk : 0 < κ) (ha : 0 < a)
    (hab : a ≤ B) (x : Velocity) :
    B^(-κ)*(∫ w in band x a B, f w) ≤ tail f x κ a - tail f x κ B ∧
    tail f x κ a - tail f x κ B ≤ a^(-κ)*(∫ w in closedBall x B, f w) := by
  have hi := outer_integrable hf hk ha x
  have h₁ : (∫ w in band x a B, f w) ≤ ∫ w in closedBall x B, f w :=
    setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ hf.nonneg)
      (Eventually.of_forall inter_subset_right)
  have hb := ha.trans_le hab
  rw [layer hf hk ha hab]
  refine ⟨?_,le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ a^(-κ)))⟩
  · rw [← integral_const_mul]
    refine integral_mono_ae (hf.integrable.const_mul _).integrableOn hi.integrableOn ?_
    filter_upwards [ae_restrict_mem (band_meas x a B)] with w hw
    rw [outer,indicator_of_mem hw.1,LocalMass.Interior.kernel,norm_sub_rev,mul_comm _ (f w)]
    have hv := mem_band.mp hw
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (ha.trans hv.1) hv.2 (by linarith)) (hf.nonneg w)
  rw [← integral_const_mul]
  refine integral_mono_ae hi.integrableOn (hf.integrable.const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem (band_meas x a B)] with w hw
  rw [outer,indicator_of_mem hw.1,LocalMass.Interior.kernel,norm_sub_rev,mul_comm _ (f w)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    ha (mem_band.mp hw).1.le (by linarith)) (hf.nonneg w)

theorem price (h : Mass f κ K) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    tail f x κ r - tail f x κ (2*r) ≤ K*2^κ := by
  have hp : 0 < r^κ := by positivity
  refine (layer_bounds h.density hk hr (by linarith : r ≤ 2*r) x).2.trans
    ((mul_le_mul_of_nonneg_left (h.ball _ (by positivity) x) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,Real.rpow_neg hr.le]
  field_simp

theorem coarse (hf : Density f) (hk : 0 < κ) (hr : 1/2 ≤ r)
    (x : Velocity) (e : Direction) (θ : ℝ) :
    part f x e κ θ r ≤ (2:ℝ)^κ := by
  have hr₀ : 0 < r := by linarith
  have hi := outer_integrable hf hk hr₀ x
  refine (setIntegral_le_integral hi (ae_of_all _ (outer_nonneg hf x κ r))).trans ?_
  rw [← mul_one ((2:ℝ)^κ),← hf.mass,← integral_const_mul]
  refine integral_mono hi (hf.integrable.const_mul _) fun w => ?_
  by_cases hw : w ∈ (closedBall x r)ᶜ
  · rw [outer,indicator_of_mem hw,LocalMass.Interior.kernel,mul_comm _ (f w)]
    have h₁ : r < ‖w-x‖ := by simpa [mem_closedBall,dist_eq_norm] using hw
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2)
      (hr.trans h₁.le) (neg_nonpos.mpr hk.le)).trans_eq ?_) (hf.nonneg w)
    rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num),inv_inv]
  rw [outer,indicator_of_notMem hw]
  exact mul_nonneg (by positivity) (hf.nonneg w)

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
