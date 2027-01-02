import FengWangKac.BoltzmannLandingFocus

/-! # The normalized mass envelope lies below pressure and contracts under doubling -/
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

def weight (f : Velocity → ℝ) (x : Velocity) (κ R : ℝ) := R^(-κ)*guard f x R

theorem weight_nn (hf : Density f) (hr : 0 < r) (x : Velocity) (κ : ℝ) :
    0 ≤ weight f x κ r := mul_nonneg (by positivity) (guard_nn hf hr x)

theorem weight_le (hf : Density f) (hr : 0 < r) (hk : 0 < κ) (hu : κ ≤ 3)
    (x : Velocity) : weight f x κ r ≤ pressure f r κ x := by
  rw [weight,← le_div_iff₀' (by positivity)]
  refine csSup_le (values_nonempty _ _ _) ?_
  rintro _ ⟨ρ,hρ,rfl⟩
  have ha := hr.trans_le hρ
  have h₁ : (r/ρ)^4 ≤ (r/ρ)^κ := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one ha).mpr hρ)
      (by norm_num;linarith)
  refine (mul_le_mul_of_nonneg_right h₁ (mass_nn hf _ _)).trans ?_
  rw [le_div_iff₀' (by positivity),Real.div_rpow hr.le ha.le,Real.rpow_neg hr.le]
  refine le_trans (b:=pressure f ρ κ x) ?_ (decreasing hf hk hr hρ x)
  rw [pressure_eq hf hk ha,Real.rpow_neg ha.le]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
    (integral_nonneg (outer_nonneg hf x κ ρ)))
  unfold mass
  field_simp

theorem guard_double (hf : Density f) (hr : 0 < r) (x : Velocity) :
    guard f x r ≤ mass f x (2*r) + guard f x (2*r)/16 := by
  have hh : 0 < 2*r := by positivity
  refine csSup_le (values_nonempty _ _ _) ?_
  rintro _ ⟨ρ,hρ,rfl⟩
  have ha := hr.trans_le hρ
  rcases le_total ρ (2*r) with h|h
  · refine (mul_le_of_le_one_left (mass_nn hf x ρ)
      (pow_le_one₀ (by positivity) ((div_le_one ha).mpr hρ))).trans ?_
    exact (setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ hf.nonneg)
      (Eventually.of_forall (closedBall_subset_closedBall h))).trans
        (le_add_of_nonneg_right (div_nonneg (guard_nn hf hh _) (by norm_num)))
  have hv := guard_bound hf hh h x
  rw [mul_div_assoc,mul_pow] at hv
  linarith only [hv,mass_nn hf x (2*r)]

theorem weight_double (hf : Density f) (hr : 0 < r) (hu : κ ≤ 3) (x : Velocity) :
    weight f x κ r ≤ r^(-κ)*mass f x (2*r) + weight f x κ (2*r)/2 := by
  have hv := mul_le_mul_of_nonneg_left (guard_double hf hr x)
    (show 0 ≤ r^(-κ) by positivity)
  have h₁ : (1:ℝ)/8 ≤ 2^(-κ) := by
    refine le_trans (b := (2:ℝ)^(-(3:ℝ))) ?_
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [Real.rpow_neg (by norm_num),Real.rpow_ofNat]
    norm_num
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg
    (show 0 ≤ r^(-κ) by positivity) (guard_nn hf (show 0 < 2*r by positivity) x))
  unfold weight
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  linarith only [hv,h₂]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
