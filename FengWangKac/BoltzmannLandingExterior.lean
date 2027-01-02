import FengWangKac.BoltzmannLandingDamping

/-! # A pressure surplus at the observation point pays for displacement and truncation -/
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

theorem extend (hm : Mass f κ K) (hk : 0 < κ) (hr : 0 < r)
    (hR : r ≤ R) (ha : R ≤ L*r) (x : Velocity) :
    pressure f R κ x ≤ K*L^κ + ∫ w, outer f x κ (L*r) w := by
  have h₀ := hr.trans_le hR
  have hl : 0 < L := pos_of_mul_pos_left (h₀.trans_le ha) hr.le
  have hf := hm.density
  have hi := cut_int hf hk h₀ x
  rw [pressure,← integral_add_compl (show MeasurableSet (closedBall x (L*r)) from measurableSet_closedBall) hi,
    outer,integral_indicator measurableSet_closedBall.compl]
  refine add_le_add ?_ (le_of_eq (setIntegral_congr_fun measurableSet_closedBall.compl ?_))
  · have he : K*L^κ = K*(L*r)^κ*r^(-κ) := by
      rw [Real.mul_rpow hl.le hr.le,Real.rpow_neg hr.le]
      field_simp
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm.ball _ (by positivity) x)
      (by positivity))
    rw [← integral_mul_const]
    exact integral_mono hi.integrableOn (hf.integrable.mul_const _).integrableOn
      (fun v => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr
        (hR.trans (le_max_left _ _)) (neg_nonpos.mpr hk.le)) (hf.nonneg v))
  intro v hv
  rw [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] at hv
  rw [LocalMass.Interior.cut,LocalMass.Interior.kernel,max_eq_right (ha.trans hv.le)]

theorem shifted (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (hx : ‖x-y‖ ≤ r) :
    pressure f r κ y ≤ 2^κ * pressure f r κ x := by
  have h := CriticalBand.shift hf hk hr hr le_rfl (by simp) x y
  have h₀ : 1+‖x-y‖/r ≤ 2 := by linarith only [(div_le_one hr).mpr hx]
  exact h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h₀ hk.le)
    (pressure_nn hf _ _ _))

theorem surplus (hm : Mass f κ K) (hk : 0 < κ) (hr : 0 < r)
    (hR : r ≤ R) (ha : R ≤ L*r) (hx : ‖x-y‖ ≤ R)
    (hp : 1 + 2^κ*(K*L^κ + P) ≤ 1 + pressure f R κ y) :
    P ≤ ∫ w, outer f x κ (L*r) w := by
  have hh := (shifted hm.density hk (hr.trans_le hR) hx).trans
    (mul_le_mul_of_nonneg_left (extend hm hk hr hR ha x)
      (by positivity : 0 ≤ (2:ℝ)^κ))
  exact le_of_add_le_add_left (le_of_mul_le_mul_left
    ((le_of_add_le_add_left hp).trans hh) (by positivity : 0 < (2:ℝ)^κ))

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
