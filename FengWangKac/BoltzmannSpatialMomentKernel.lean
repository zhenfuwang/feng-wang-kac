import FengWangKac.BoltzmannHSLkCubic
import FengWangKac.BoltzmannCapMassGrowth

/-! # A quadratic ball bound controls the singular partner cost for all very soft exponents -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SpatialMoment
open Relaxation Continuation.Uniform LocalMass.Interior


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


variable {p₀ p₁ : ℝ}

theorem inverse_bound (hf : Density f) (hg : CapMass.Growth f 0 K m) (hK : 1 ≤ K)
    (hκ : 0 < κ) (hm : κ < m) (x : Velocity) :
    Expected volume (LocalMass.Interior.kernel f x κ) (CapMass.budget K m κ) := by
  let r (i : ℕ) := (1/2:ℝ)^i
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh (i : ℕ) : Expected volume (cut f x κ (r i)) (CapMass.budget K m κ) := by
    have h : CapMass.Growth f (r i) K m := fun z hz _ hu => hg _ hz hz.le hu
    exact (h.ball hf hK (hκ.trans hm) x).full_cut hf (by linarith) hκ hm (hr i)
      (pow_le_one₀ (by norm_num) (by norm_num))
  refine expected_limit hh (fun i => cut_nn hf _ _ _) ?_
  have he : ∀ᵐ v : Velocity ∂volume, v ≠ x := by simp [ae_iff]
  filter_upwards [he] with v hv
  have hd : 0 < ‖v-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (ge_mem_nhds hd)] with i hi
  rw [LocalMass.Interior.cut,max_eq_right hi,LocalMass.Interior.kernel]

def penalty (α K : ℝ) := CapMass.budget K 2 (-(α+2)*2)

theorem partner_bound (hf : LogSlice f c C a A L) (hα : α ∈ Ioo (-3:ℝ) (-2))
    (hg : CapMass.Growth f 0 K 2) (hK : 1 ≤ K) (v : Velocity) :
    Expected volume (partnerCost α f v) (moment 2 f + penalty α K) := by
  have hd : Density f := ⟨hf.continuous.measurable,fun w => (hf.density.pos w).le,
    hf.density.integrable,hf.density.mass⟩
  have hh : Expected volume (Relaxation.weight 2 f) (moment 2 f) :=
    ⟨weight_int hf (by decide),le_rfl⟩
  have hk := inverse_bound hd hg hK (show 0 < -(α+2)*2 by linarith [hα.2])
    (by linarith [hα.1]) v
  have he : (fun w => (speed (v,w) ^ (α+2)) ^ 2 * f w) = LocalMass.Interior.kernel f v (-(α+2)*2) := by
    funext w
    change (‖v-w‖^(α+2))^2 * f w = f w * ‖w-v‖^(-(-(α+2)*2))
    rw [norm_sub_rev,← Real.rpow_mul_natCast (norm_nonneg _),mul_comm]
    rw [show -(-(α+2)*2) = (α+2)*(↑(2:ℕ):ℝ) by push_cast; ring]
  rw [← he] at hk
  exact hh.add hk

end SpatialMoment
end FengWangKac.Boltzmann.Continuation.Viscosity
