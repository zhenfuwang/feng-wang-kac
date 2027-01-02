import FengWangKac.BoltzmannRadialPressureShell

/-! # Telescoping the pressure on annuli, with and without angular restriction -/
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

def tail (f : Velocity → ℝ) (x : Velocity) (κ r : ℝ) :=
  ∫ w, outer f x κ r w

def part (f : Velocity → ℝ) (x : Velocity) (e : Direction) (κ θ r : ℝ) :=
  ∫ w in AngularPressure.cone x e θ, outer f x κ r w

theorem layer (hf : Density f) (hk : 0 < κ) (ha : 0 < a)
    (hab : a ≤ B) (x : Velocity) :
    tail f x κ a - tail f x κ B =
      ∫ w in band x a B, outer f x κ a w := by
  have hi := outer_integrable hf hk ha x
  rw [tail,tail,← integral_sub hi (outer_integrable hf hk (ha.trans_le hab) x),
    ← integral_indicator (band_meas _ _ _)]
  congr 1
  funext w
  by_cases h : w ∈ closedBall x B
  · have he : w ∉ (closedBall x B)ᶜ := not_not.mpr h
    rw [show outer f x κ B w = 0 from indicator_of_notMem he _,sub_zero]
    by_cases hh : w ∈ (closedBall x a)ᶜ
    · rw [indicator_of_mem (show w ∈ band x a B from ⟨hh,h⟩)]
    rw [indicator_of_notMem (show w ∉ band x a B from fun hv => hh hv.1)]
    exact indicator_of_notMem hh _
  have hh : w ∈ (closedBall x a)ᶜ := fun hv => h (closedBall_subset_closedBall hab hv)
  rw [indicator_of_notMem (show w ∉ band x a B from fun hv => h hv.2)]
  unfold outer
  rw [indicator_of_mem hh,indicator_of_mem (show w ∈ (closedBall x B)ᶜ from h),sub_self]

theorem part_le (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (x : Velocity)
    (e : Direction) (θ : ℝ) :
    part f x e κ θ r - part f x e κ θ (2*r) ≤
      r^(-κ)*(∫ w in shell x e θ r, f w) := by
  have hi := outer_integrable hf hk hr x
  have hi' := outer_integrable hf hk (by positivity : 0 < 2*r) x
  rw [part,part,← integral_sub hi.integrableOn hi'.integrableOn,
    shell,← Measure.restrict_restrict (band_meas _ _ _),← integral_const_mul,
    ← integral_indicator (band_meas _ _ _)]
  refine integral_mono (hi.integrableOn.sub hi'.integrableOn)
    (((hf.integrable.const_mul _).indicator (band_meas _ _ _)).integrableOn) ?_
  intro w
  simp only [outer]
  by_cases h : w ∈ closedBall x (2*r)
  · rw [indicator_of_notMem (show w ∉ (closedBall x (2*r))ᶜ from not_not.mpr h),sub_zero]
    by_cases hh : w ∈ (closedBall x r)ᶜ
    · rw [indicator_of_mem hh,indicator_of_mem (show w ∈ band x r (2*r) from ⟨hh,h⟩),
        LocalMass.Interior.kernel,mul_comm _ (f w)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr
        (le_of_not_ge (by simpa [mem_closedBall,dist_eq_norm] using hh)) (by linarith)) (hf.nonneg _)
    rw [indicator_of_notMem hh,indicator_of_notMem (show w ∉ band x r (2*r) from fun hv => hh hv.1)]
  have hh : w ∈ (closedBall x r)ᶜ := fun hv =>
    h (closedBall_subset_closedBall (by linarith) hv)
  rw [indicator_of_notMem (show w ∉ band x r (2*r) from fun hv => h hv.2),
    indicator_of_mem hh,indicator_of_mem (show w ∈ (closedBall x (2*r))ᶜ from h),sub_self]

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
