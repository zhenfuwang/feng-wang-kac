import FengWangKac.BoltzmannFarDecayThreshold

/-! # Selecting the moment order before the radius and the size of the perturbation -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}

theorem weaken (hg : CapMass.Growth f a U j) (hU : 1 ≤ U) (hk : κ ≤ j) :
    CapMass.Growth f a U κ := fun _ hr ha hu =>
  (hg _ hr ha hu).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hu hk) (zero_le_one.trans hU))

theorem critical (hg : CapMass.Growth f a U κ) (hU : 1 ≤ U) (he : ε ≤ 1)
    (hh : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε n) : CapMass.Growth f 0 U κ := by
  intro r hr _ hu
  rcases le_total a r with h|h
  · exact hg _ hr h hu
  refine CapMass.peak_le fun x => ?_
  by_cases hs : 0 ≤ sample (CapMass.cap r) f x
  · exact (le_mul_of_one_le_left hs (one_le_pow₀ (n := n) (le_add_of_nonneg_right (norm_nonneg x)))).trans
      ((hh _ ⟨hr,h⟩ x).trans (mul_le_mul_of_nonneg_right (he.trans hU) (by positivity)))
  exact le_trans (lt_of_not_ge hs).le (by positivity)

def Start (κ U M a ε : ℝ) (n₁ n₂ : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄, Density f → CapMass.Growth f a U 3 →
    Expected volume (Relaxation.weight n₂ f) M → Light f a κ ε n₁

theorem starting (hk : κ ∈ Ioo (0:ℝ) 3) (hU : 1 ≤ U) (hε : 0 < ε) (n₁ : ℕ) :
    ∃ n₂ : ℕ, 0 < n₂ ∧ ∀ M : ℝ, ∀ ⦃R : ℝ⦄, 0 < R →
      ∃ a ∈ Ioc (0:ℝ) (1/5), a ≤ R ∧ Start κ U M a ε n₁ n₂ := by
  obtain ⟨k,hk₀,hchoose⟩ := CapMass.MorreyData.choose_order hk.1 hk.2 n₁
  refine ⟨k+n₁,by omega,fun M R hR => ?_⟩
  obtain ⟨a,⟨ha,ha'⟩,ha₁⟩ := (((eventually_mem_set.mpr (Ioc_mem_nhdsGT
    (by norm_num : (0:ℝ) < 1/5))).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hR))).and
      (hchoose (M := M) hU hε)).exists
  exact ⟨a,ha,ha'.2,fun {_} hd hv hh => (ha₁ hd hv hh).mass⟩

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
