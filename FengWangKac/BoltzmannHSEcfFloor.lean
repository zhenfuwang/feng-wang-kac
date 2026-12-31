import FengWangKac.BoltzmannHSEceJoint

/-! # Pointwise positivity and time Lipschitz bounds on an interior cylinder -/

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


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
theorem positive_mean (hf : Density f) (hF : Floor f X κ₀)
    (hx : ‖x‖ ≤ X) (hr : r ∈ Ioc (0:ℝ) 1) :
    8*κ₀ ≤ mean r f x := by
  have ha := area_pos hr.1
  have hi := ((cone_integrable hr.1).comp_sub_right x).mul_const (8*κ₀)
  rw [mean,le_div_iff₀ ha,mul_comm,area,← integral_sub_right_eq_self (cone r) x,
    ← integral_mul_const,sample]
  refine integral_mono_ae hi ((probe_cone hr.1).int hf x) ?_
  filter_upwards [hF] with v hv
  rcases le_total r ‖v-x‖ with hh|hh
  · rw [cone_zero hr.1 hh,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hv (by linarith [norm_sub_norm_le v x,hr.2]))
    (cone_mem hr.1 _).1

theorem positive_value (hf : Density f) (hF : Floor f X κ₀)
    (hc : Controlled (value f) (X+4) C δ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hx : ‖x‖ ≤ X) : 8*κ₀ ≤ value f x := by
  refine ge_of_tendsto (mean_limit hf hc hC hδ hx) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  exact positive_mean hf hF hx hr

theorem density_distance (hp : Parabolic u (X+4) δ C t τ)
    (h₀ : C ≤ K) (hK : 0 ≤ K) {q : ℝ → Velocity → ℝ}
    (hd : ∀ a ∈ Ioo t τ, ∀ x, ‖x‖ ≤ X →
      HasDerivAt (fun z => value (u z) x) (q a x) a)
    (hm : ∀ a ∈ Ioo t τ, ∀ x, ‖x‖ ≤ X → |q a x| ≤ K)
    (ha : a ∈ Ioo t τ) (hc : c ∈ Ioo t τ) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) :
    |value (u a) x - value (u c) y| ≤ K * (‖x-y‖^δ + |a-c|) := by
  have h₁ := (control_of_parabolic hp h₀ hK (Ioo_subset_Icc_self ha)).2 x
    (by linarith) y (by linarith)
  have h₂ := (convex_Ioo t τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => value (u z) y) (f' := fun z => q z y)
    (fun z hz => (hd z hz y hy).hasDerivWithinAt)
    (fun z hz => (Real.norm_eq_abs _).trans_le (hm z hz _ hy)) hc ha
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h₂
  rw [mul_add]
  exact (abs_sub_le _ (value (u a) y) _).trans (add_le_add h₁ h₂)

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
