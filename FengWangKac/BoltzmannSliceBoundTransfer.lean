import FengWangKac.BoltzmannSliceBoundWeight

/-! # Transferring ball mass bounds below a fixed height by strong convergence -/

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

open CapMass LocalMass LocalMass.Interior

/-- The allowed error depends on the stopping height. The new growth
constant is independent of it, so the barrier can be fixed first. -/
theorem transfer (hK : 0 < K) (hj : j ∈ Ioo (0:ℝ) 3) (hM : 0 ≤ M) :
    ∃ δ > (0:ℝ), ∀ ⦃f g : Velocity → ℝ⦄, Density f → Density g →
      velocityL1 f g ≤ δ → (∀ y, f y ≤ M) → CapMass.Growth g 0 K j →
      ∀ v r, 0 < r → r ≤ 1 → Morrey.mass v r f ≤ 128*(K+1)*r^j := by
  obtain ⟨a,ha,_,hh⟩ := Fisher.Clipped.small_factor (sub_pos.mpr hj.2)
    (show 0 < K+1 by positivity) (π*4/3*M)
  refine ⟨a^j,by positivity,?_⟩
  intro f g hf hg he hx h v r hr hu
  have hf' : CapMass.Growth f 0 (K+1) j := by
    intro s hs _ hs'
    rcases le_total s a with hz|hz
    · have hb := of_bounded hf (ae_of_all _ hx) hM (le_refl (3:ℝ)) s hs hs.le hs'
      have hm := mul_le_mul_of_nonneg_right (hh s ⟨hs,hz⟩) (Real.rpow_nonneg hs.le j)
      rw [mul_assoc,← Real.rpow_add hs,sub_add_cancel] at hm
      exact hb.trans hm
    refine peak_le fun x => ?_
    have hb := ((le_abs_self _).trans ((probe_cap hs).sample_dist hf hg x)).trans
      (he.trans (Real.rpow_le_rpow ha.le hz hj.1.le))
    have hh' := (sample_peak hg hs x).trans (h s hs hs.le hs')
    linarith only [hb,hh']
  exact hf'.transfer hf EventuallyEq.rfl v hr hu

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
