import FengWangKac.BoltzmannHSEbcShell

/-! # Convolution estimates inside and outside the controlled scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

open Nested.Endpoint

def kernel (f : Velocity → ℝ) (x : Velocity) (μ : ℝ) (v : Velocity) := f v * ‖v-x‖^(-μ)

theorem kernel_nn (hf : Density f) (x : Velocity) (μ : ℝ) (v : Velocity) :
    0 ≤ kernel f x μ v :=
  mul_nonneg (hf.nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem kernel_meas (hf : Density f) (x : Velocity) (μ : ℝ) :
    Measurable (kernel f x μ) :=
  hf.measurable.mul ((measurable_id.sub measurable_const).norm.pow_const (-μ))

theorem BallGrowth.inside (hg : BallGrowth f x 0 C α) (hf : Density f)
    (hc : 0 ≤ C) (hμ : 0 < μ) (ha : μ < α) (hR : 0 < R) :
    Expected (volume.restrict (closedBall x R)) (kernel f x μ)
      (invCost C α μ * R^(α-μ)) := by
  have hh (n : ℕ) : BallGrowth f x (Nested.Endpoint.scale R n) C α :=
    fun s hs _ => hg s hs hs.le
  have hs (n : ℕ) : Nested.Endpoint.scale R n ≤ R := by simpa using scale_antitone hR (Nat.zero_le n)
  refine expected_limit (fun n => (hh n).truncated hf hc hμ ha (scale_pos hR n) (hs n))
    (fun _ => cut_nn hf _ _ _) ?_
  have ht : Tendsto (Nested.Endpoint.scale R) atTop (𝓝 0) := by
    simpa only [Nested.Endpoint.scale,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).const_mul R
  have he : ∀ᵐ v : Velocity ∂volume, v ≠ x := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae he] with v hv
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (ge_mem_nhds (norm_sub_pos_iff.mpr hv))] with n hn
  simp only [cut,max_eq_right hn,kernel]

theorem BallGrowth.full_cut (hg : BallGrowth f x r C α) (hf : Density f)
    (hc : 0 ≤ C) (hμ : 0 < μ) (ha : μ < α) (hr : 0 < r) (hu : r ≤ 1) :
    Expected volume (cut f x μ r) (invCost C α μ + 1) := by
  have hi := cut_int hf hμ hr x
  have h₁ := (hg.truncated hf hc hμ ha hr hu).le
  rw [Real.one_rpow,mul_one] at h₁
  refine ⟨hi,?_⟩
  rw [← integral_add_compl (measurableSet_closedBall (x := x) (ε := 1)) hi]
  refine add_le_add h₁ (le_trans (integral_mono_ae hi.integrableOn
    hf.integrable.integrableOn ?_) (le_trans (setIntegral_le_integral hf.integrable
    (ae_of_all _ hf.nonneg)) hf.mass.le))
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with v hv
  rw [mem_compl_iff,mem_closedBall,dist_eq_norm] at hv
  simpa using cut_inside hf hμ zero_lt_one ((le_of_not_ge hv).trans (le_max_right r _))

theorem BallGrowth.outside (hg : BallGrowth f x r C α) (hf : Density f)
    (hc : 0 ≤ C) (hμ : 0 < μ) (ha : μ < α) (hr : 0 < r) (hu : r ≤ 1)
    (hs : r ≤ s) :
    Expected (volume.restrict (closedBall x s)ᶜ) (kernel f x μ) (invCost C α μ + 1) := by
  have he := hg.full_cut hf hc hμ ha hr hu
  have hh : Expected (volume.restrict (closedBall x s)ᶜ) (cut f x μ r) (invCost C α μ + 1) :=
    ⟨he.integrable.integrableOn,(setIntegral_le_integral he.integrable
      (ae_of_all _ (cut_nn hf _ _ _))).trans he.le⟩
  refine hh.mono_ae (kernel_meas hf _ _) (ae_of_all _ (kernel_nn hf _ _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with v hv
  rw [mem_compl_iff,mem_closedBall,dist_eq_norm] at hv
  rw [kernel,cut,max_eq_right (hs.trans (le_of_not_ge hv))]

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
