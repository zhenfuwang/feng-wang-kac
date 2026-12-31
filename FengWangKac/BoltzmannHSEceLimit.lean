import FengWangKac.BoltzmannHSEcdLebesgue

/-! # Uniform convergence of the derivatives of cone averages -/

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
theorem mean_limit (hf : Density f) (hc : Controlled (value f) (X+4) C δ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hx : ‖x‖ ≤ X) :
    Tendsto (fun r => mean r f x) (𝓝[>] 0) (𝓝 (value f x)) := by
  have ht := (small_rpow hδ).const_mul C
  rw [mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 4 by norm_num)] with r hr
  have ha := area_pos hr.1
  rw [Real.dist_eq,mean,show sample (cone r) f x / area r - value f x =
    (sample (cone r) f x - area r * value f x) / area r by
    rw [sub_div,mul_div_cancel_left₀ _ ha.ne'],abs_div,abs_of_pos ha,
    div_le_iff₀ ha,mul_comm _ (area r)]
  exact sample_const hf hc hC hδ.le hr.1 hx (by rw [sub_self,norm_zero,zero_add]) hr.2

theorem uniform_mean (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (ho : ∀ a ∈ Ioo t τ, Flat (flux b γ (u a)) (X+2) C radius δ)
    (hx : ‖x‖ ≤ X) :
    TendstoUniformlyOn (fun r a => mean r (flux b γ (u a)) x)
      (fun a => value (flux b γ (u a)) x) (𝓝[>] 0) (Ioo t τ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT radius_pos,Ioc_mem_nhdsGT zero_lt_one,
    small_cost hδ (half_pos hε) (sumCost C δ)] with r hr hu he
  intro a ha
  rw [Real.dist_eq]
  exact (Signal.approx (ho a ha) (flux_signal hl (ht.trans ha.1.le)) hC hδ
    hr hu.2 hx).trans_lt (he.trans_lt (half_lt_self hε))

theorem derivative (hl : S.Limit φ u)
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (ho : ∀ a ∈ Ioo t τ, Flat (flux b γ (u a)) (X+2) M radius η)
    (hp : Parabolic u (X+4) δ C t τ) (ha : a ∈ Ioo t τ) (hx : ‖x‖ ≤ X) :
    HasDerivAt (fun z => value (u z) x) (value (flux b γ (u a)) x) a := by
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun r z => mean r (u z) x)
    (g := fun z => value (u z) x) isOpen_Ioo (uniform_mean hl ht hM hη ho hx) ?_ ?_ ha
  · filter_upwards [self_mem_nhdsWithin] with r hr
    intro z hz
    exact (sample_deriv hl (ht.trans_lt hz.1) (probe_cone (mem_Ioi.mp hr)) x).div_const _
  intro z hz
  exact mean_limit (hl.density _ (ht.trans hz.1.le))
    (control_of_parabolic hp le_rfl hC (Ioo_subset_Icc_self hz)) hC hδ hx

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
