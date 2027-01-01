import FengWangKac.BoltzmannLocalFisherAlternative

/-! # Transfer the weak time distribution from square-root translations to ball masses -/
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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

/-- Measure the time distribution of local squared translation differences. -/
def gaps (u : ℝ → Velocity → ℝ) (T H ν r A : ℝ) :=
  {t ∈ Ioo (T-H*r^ν) T | ∃ x z : Velocity, ‖z‖ ≤ r ∧
    A < ∫ v in closedBall x r, squareGap (u t) z v}

def WeakGaps (u : ℝ → Velocity → ℝ) (T H ν κ : ℝ) :=
  ∀ δ > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ A > (0:ℝ),
    A*volume.real (gaps u T H ν r A) ≤ δ*r^(κ+ν)

theorem distribution (hl : S.Limit φ u) (hr : 0 < r) (hH : 0 < H)
    (hν : 0 < ν) (hJ : 2 ≤ J) (ht : H*r^ν ≤ T) (hA : 0 < A) :
    volume.real (FreeCone.levels u T H ν r A) ≤
      volume.real (gaps u T H ν (J*r) (A/4)) +
      volume.real (FreeCone.levels u T H ν (J*r) (J^3*A/4)) := by
  let W := Ioo (T-H*(J*r)^ν) T
  have he : Ioo (T-H*r^ν) T ⊆ W := Ioo_subset_Ioo (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le
      (le_mul_of_one_le_left hr.le (by linarith)) hν.le) hH.le) _) le_rfl
  have hu : gaps u T H ν (J*r) (A/4) ∪ FreeCone.levels u T H ν (J*r) (J^3*A/4) ⊆ W :=
    union_subset (fun _ h => h.1) (fun _ h => h.1)
  refine le_trans (measureReal_mono ?_ (measure_ne_top_of_subset hu measure_Ioo_lt_top.ne))
    (measureReal_union_le _ _)
  rintro t ⟨ht',x,hx⟩
  have hf := hl.density t ((sub_nonneg.mpr ht).trans ht'.1.le)
  rcases alternative hf hr hJ hA hx with ⟨z,hz,hh⟩|hh
  · exact Or.inl ⟨he ht',x,z,hz,hh⟩
  exact Or.inr ⟨he ht',hh⟩

def controlled (u : ℝ → Velocity → ℝ) (T H ν r Y : ℝ) :=
  ∀ A > (0:ℝ), A*volume.real (FreeCone.levels u T H ν r A) ≤ Y

theorem transfer (hl : S.Limit φ u) (hr : 0 < r) (hH : 0 < H)
    (hν : 0 < ν) (hJ : 2 ≤ J) (ht : H*r^ν ≤ T)
    (h₁ : ∀ A > (0:ℝ), A*volume.real (gaps u T H ν (J*r) A) ≤ X)
    (h₂ : controlled u T H ν (J*r) Y) :
    controlled u T H ν r (4*X+4/J^3*Y) := by
  intro A hA
  have hp : 0 < J := by linarith
  refine (mul_le_mul_of_nonneg_left (distribution hl hr hH hν hJ ht hA) hA.le).trans ?_
  rw [mul_add]
  refine add_le_add (by linarith only [h₁ (A/4) (by positivity)]) ?_
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left
    (h₂ (J^3*A/4) (by positivity)) (by positivity))

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
