import FengWangKac.BoltzmannHSEcdSum

/-! # Uniform convergence to a signed representative -/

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

namespace Signal
theorem limit (ho : Flat f (X+2) C R δ) (hf : Signal f)
    (hc : 0 ≤ C) (hR : 0 < R) (hδ : 0 < δ) (hx : ‖x‖ ≤ X) :
    Tendsto (fun r => mean r f x) (𝓝[>] 0) (𝓝 (value f x)) := by
  apply tendsto_nhds_limUnder
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨r,h₁,h₂⟩ := ((small_cost hδ h₀ (sumCost C δ)).and
    (Ioc_mem_nhdsGT (lt_min hR zero_lt_one))).exists
  have ha (s) (hs : s ∈ Ioc 0 r) : |mean r f x - mean s f x| ≤ ε/3 :=
    (all_scales ho hf hc hδ ⟨h₂.1,h₂.2.trans (min_le_left _ _)⟩
      (h₂.2.trans (min_le_right _ _)) hs.1 hs.2 hx).trans h₁
  refine ⟨_ '' Ioc 0 r,image_mem_map (Ioc_mem_nhdsGT h₂.1),?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨a,ha',rfl⟩
  rw [Real.dist_eq]
  have hh := ha s hs
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ (mean r f x) _).trans_lt
    ((add_le_add hh (ha a ha')).trans_lt (by linarith))

theorem approx (ho : Flat f (X+2) C R δ) (hf : Signal f)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hr : r ∈ Ioc 0 R) (hu : r ≤ 1) (hx : ‖x‖ ≤ X) :
    |value f x - mean r f x| ≤ sumCost C δ * r^δ := by
  have ht := limit ho hf hc (hr.1.trans_le hr.2) hδ hx
  rw [abs_sub_comm]
  refine le_of_tendsto ((ht.const_sub _).abs) ?_
  filter_upwards [Ioc_mem_nhdsGT hr.1] with s hs
  exact all_scales ho hf hc hδ hr hu hs.1 hs.2 hx

theorem modulus (ho : Flat f (X+2) C R δ) (hf : Signal f)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hr : r ∈ Ioc 0 R) (hu : r ≤ 1)
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) (he : ‖x-y‖ ≤ r) :
    |value f x - value f y| ≤ (2*sumCost C δ + C)*r^δ := by
  have h₁ := approx ho hf hc hδ hr hu hx
  have h₂ := approx ho hf hc hδ hr hu hy
  have h₃ := ho _ hr x (by linarith) y (by linarith) he
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (mean r f x) _).trans ((add_le_add h₁
    ((abs_sub_le _ (mean r f y) _).trans (add_le_add h₃ h₂))).trans (le_of_eq (by ring)))

end Signal
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
