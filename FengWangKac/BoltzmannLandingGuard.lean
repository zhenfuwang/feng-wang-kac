import FengWangKac.BoltzmannLandingFar
import FengWangKac.BoltzmannLandingNear

/-! # Backward control using the supremum of normalized ball masses above a length -/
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

def values (f : Velocity → ℝ) (y : Velocity) (R : ℝ) : Set ℝ :=
  {m | ∃ ρ ≥ R, m = (R/ρ)^4 * mass f y ρ}

def guard (f : Velocity → ℝ) (y : Velocity) (R : ℝ) := sSup (values f y R)

theorem mass_nn (hf : Density f) (y : Velocity) (R : ℝ) : 0 ≤ mass f y R :=
  integral_nonneg hf.nonneg

theorem values_nonempty (f : Velocity → ℝ) (y : Velocity) (R : ℝ) :
    (values f y R).Nonempty := ⟨_,R,le_rfl,rfl⟩

theorem values_le (hf : Density f) (hR : 0 < R) (y : Velocity) :
    ∀ m ∈ values f y R, m ≤ 1 := by
  rintro _ ⟨ρ,hρ,rfl⟩
  have hp := hR.trans_le hρ
  exact (mul_le_of_le_one_left (mass_nn hf _ _)
    (pow_le_one₀ (by positivity) ((div_le_one (hR.trans_le hρ)).mpr hρ))).trans
    ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq hf.mass)

theorem guard_le (hf : Density f) (hR : 0 < R) (y : Velocity) : guard f y R ≤ 1 :=
  csSup_le (values_nonempty _ _ _) (values_le hf hR y)

theorem guard_bound (hf : Density f) (hR : 0 < R) (hρ : R ≤ ρ) (y : Velocity) :
    (R/ρ)^4 * mass f y ρ ≤ guard f y R :=
  le_csSup (show BddAbove (values f y R) from ⟨1,values_le hf hR y⟩) ⟨ρ,hρ,rfl⟩

theorem mass_guard (hf : Density f) (hR : 0 < R) (hρ : R ≤ ρ) (y : Velocity) :
    mass f y ρ ≤ (ρ/R)^4 * guard f y R := by
  have hp := hR.trans_le hρ
  have h := guard_bound hf hR hρ y
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (ρ/R)^4))

theorem guard_nn (hf : Density f) (hR : 0 < R) (y : Velocity) : 0 ≤ guard f y R :=
  (mul_nonneg (by positivity) (mass_nn hf _ _)).trans (guard_bound hf hR le_rfl y)

theorem guard_mono (hf : Density f) (hR : 0 < R) (hρ : R ≤ ρ) (y : Velocity) :
    guard f y R ≤ guard f y ρ := by
  refine csSup_le (values_nonempty _ _ _) ?_
  rintro _ ⟨a,ha,rfl⟩
  have hp := hR.trans_le ha
  have h₁ := hR.trans_le hρ
  rcases le_total a ρ with h|h
  · have hm : mass f y a ≤ mass f y ρ := setIntegral_mono_set hf.integrable.integrableOn
      (ae_of_all _ hf.nonneg) (Eventually.of_forall (closedBall_subset_closedBall h))
    have hh := mass_guard hf h₁ le_rfl y
    rw [div_self h₁.ne',one_pow,one_mul] at hh
    exact (mul_le_of_le_one_left (mass_nn hf _ _)
      (pow_le_one₀ (by positivity) ((div_le_one (hR.trans_le ha)).mpr ha))).trans (hm.trans hh)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hρ (hR.trans_le ha).le) 4) (mass_nn hf _ _)).trans
    (guard_bound hf h₁ h y)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
