import FengWangKac.BoltzmannLogMorreyContinue

/-! # Removing the cutoff in the inverse moment on the data and on the solution -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing

theorem AllCuts.expected (h : AllCuts f κ I) (hf : Density f) (hκ : 0 < κ) (x : Velocity) :
    Expected volume (Interior.kernel f x κ) I := by
  let r (i : ℕ) := (1/2:ℝ)^i
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh (i : ℕ) : Expected volume (Interior.cut f x κ (r i)) I :=
    ⟨cut_int hf hκ (hr i) x,h _ (hr i) x⟩
  refine expected_limit hh (fun i => cut_nn hf _ _ _) ?_
  have he : ∀ᵐ v : Velocity ∂volume, v ≠ x := by simp [ae_iff]
  filter_upwards [he] with v hv
  have hd : 0 < ‖v-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (ge_mem_nhds hd)] with i hi
  rw [LocalMass.Interior.cut,max_eq_right hi,LocalMass.Interior.kernel]

theorem initial_cuts (hf : Datum f C a L) (hd : Density f) (hκ : κ ∈ Ioo (0:ℝ) 3)
    (hi : ∀ x, (∫ v, f v * ‖v-x‖^(-κ)) ≤ I) : AllCuts f κ I := by
  have hu : ∀ᵐ v ∂volume, f v ≤ C := ae_of_all _ fun v =>
    (hf.upper v).trans (bell_cap hf.amplitude.le hf.decay.le v)
  have h₁ := CapMass.of_bounded hd hu hf.amplitude.le le_rfl
  have h₂ : CapMass.Growth f 0 (max (π*4/3*C) 1) 3 := fun r hr hl h =>
    (h₁ r hr hl h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro r hr x
  have h₃ := SpatialMoment.inverse_bound hd h₂ (le_max_right _ _) hκ.1 hκ.2 x
  refine (integral_mono_ae (cut_int hd hκ.1 hr x) h₃.integrable ?_).trans (hi x)
  have he : ∀ᵐ v : Velocity ∂volume, v ≠ x := by simp [ae_iff]
  filter_upwards [he] with v hv
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hv)
    (le_max_right _ _) (neg_nonpos.mpr hκ.1.le)) (hd.nonneg v)

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
