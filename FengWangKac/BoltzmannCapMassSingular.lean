import FengWangKac.BoltzmannCapMassTrace

/-! # Concentration and essential unboundedness on the first singular time slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

open Partial Partial.Smoothing Terminal

theorem no_power (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (ht : FiniteLife b γ f T) (hm : κ < m) (K : ℝ) :
    ¬ Growth (u T) 0 K m := by
  obtain ⟨n,_,h⟩ := critical_obstruction hl hf hb hg hd he hκ ht
  exact fun hw => h (hw.trace hl ht.1.le (by linarith) hm n)

/-- No constants, however large, suffice for a power improvement even if
only arbitrarily small balls are tested on the terminal slice. -/
theorem concentration (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (ht : FiniteLife b γ f T) (hm : κ < m) (K : ℝ) (hR : 0 < R) :
    ∃ r ∈ Ioc (0:ℝ) R, ∃ x, K*r^m < ∫ v in closedBall x r, u T v := by
  by_contra! hh
  have hf' := hl.density T ht.1.le
  refine no_power hl hf hb hg hd he hκ ht hm (max K (R^m)⁻¹) ?_
  intro r hr _ _
  refine peak_le fun x => (sample_ball hf' hr x).trans ?_
  rcases le_total r R with hu|hu
  · exact (hh _ ⟨hr,hu⟩ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine (setIntegral_le_integral hf'.integrable (ae_of_all _ hf'.nonneg)).trans
    (hf'.mass.trans_le ?_)
  rw [← inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hR m))]
  exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hR.le hu (by linarith))
    (by positivity) (by positivity)

theorem unbounded (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hκ : 2 ≤ κ)
    (ht : FiniteLife b γ f T) (M : ℝ) :
    ¬ (∀ᵐ v, u T v ≤ M) := by
  have hu : κ < 3 := by linarith [S.soft.1,hb.exponent.1]
  intro h
  exact no_power hl hf hb hg hd he hκ ht hu _ (of_bounded (hl.density T ht.1.le)
    (h.mono fun _ hv => hv.trans (le_max_left _ 0)) (le_max_right _ _) le_rfl)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
