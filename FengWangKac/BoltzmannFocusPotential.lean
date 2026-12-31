import FengWangKac.BoltzmannFocusCriterion

/-! # Untruncated critical inverse moments on a fixed time slice -/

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

open LocalMass.Interior

theorem off_center (x : Velocity) : ∀ᵐ v ∂volume, v ≠ x := by
  rw [ae_iff]
  simp

theorem Bounded.expected (h : Bounded f κ) (hf : Density f) (hk : 0 < κ) :
    ∃ B ≥ (0:ℝ), ∀ x, Expected volume (Interior.kernel f x κ) B := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun x => ?_⟩
  let r (i : ℕ) := (1/2:ℝ)^i
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh (i : ℕ) : Expected volume (Interior.cut f x κ (r i)) B :=
    ⟨cut_int hf hk (hr i) x,h _ (hr i) x⟩
  refine expected_limit hh (fun i => cut_nn hf _ _ _) ?_
  filter_upwards [off_center x] with v hv
  have hd : 0 < ‖v-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (ge_mem_nhds hd)] with i hi
  rw [Interior.cut,max_eq_right hi,Interior.kernel]

def Inverse (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ x, Expected volume (Interior.kernel (Relaxation.weight n f) x κ) B

theorem dominated (hf : Density f) (hk : 0 < κ) (a : ℝ)
    (hv : v ≠ x) (n : ℕ) :
    Interior.cut f x κ a v ≤ Interior.kernel (Relaxation.weight n f) x κ v := by
  exact mul_le_mul (le_mul_of_one_le_left (hf.nonneg v) (one_le_pow₀ (bracket_ge_one v)))
    (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) (le_max_right a _)
      (neg_nonpos.mpr hk.le)) (by positivity)
      (mul_nonneg (pow_nonneg (bracket_pos _).le _) (hf.nonneg _))

theorem Inverse.budget (h : Inverse f κ n B) (hf : Density f) (hk : 0 < κ) (hr : 0 < r) :
    Budget f r κ B := by
  intro x
  refine (integral_mono_ae (cut_int hf hk hr x) (h x).integrable ?_).trans (h x).le
  filter_upwards [off_center x] with v hv
  exact dominated hf hk r hv n

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
