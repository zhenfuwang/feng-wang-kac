import FengWangKac.BoltzmannHSEbuJoin

/-! # Improved complementary-sector bound after exact simultaneous translation -/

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
theorem residual_expected (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hk : 0 < κ₀) (hF : Floor f X κ₀) (hx : ‖x‖ ≤ X) (hh : ‖h‖ ≤ r)
    (hξ : 0 < ξ) (hξ' : ξ < 1-ν₀) :
    Expected volume (fun p => r^ν₀ * |residual b L A r γ f x h p|)
      (compactAllowance ν₀ G D L A M δ ξ κ₀ r + remoteAllowance ν₀ G r B M) := by
  have hr := hs.positive
  have hv := hf.positive
  have hu := hf.good (by linarith [hs.short,hs.unit]) hh
  have hy := endpoint_soft ⟨hv,hf.below⟩ hγ
  have ht : ξ ≤ 1 := by linarith
  have hm : Measurable (fun p => r^ν₀ * |residual b L A r γ f x h p|) :=
    measurable_const.mul (residual_meas hf.basic hr b L A γ x h).abs
  refine by_fibers hm (fun _ => mul_nonneg (by positivity) (abs_nonneg _))
    (compactPrice_expected hf hs hg.size hb.upper_pos hk hx hh hξ hξ')
    (remoteCharge_expected hf hr hg.size hh x) ?_
  filter_upwards [hu,hF] with w hw hl
  rcases switch_or_zero hs hh x w b γ f with hw'|hw'
  · refine ⟨_,compactCharge_expected hf hw' hγ hb hg hk hx hw hl ht,?_⟩
    filter_upwards [hu] with v hv'
    rcases le_total ‖v-x‖ 1 with hv₁|hv₁
    · exact (compact_residual hf hw' hb hg hx hv₁ hv' hy).trans
        (le_add_of_nonneg_right (remoteCharge_nn hf.basic hr hg.size _ _ _ _))
    have h₀ : γ ∈ Icc (-3:ℝ) (-2) := ⟨hy.1,by linarith⟩
    exact (remote_residual hf.basic hw' hg hv₁ h₀).trans
      (le_add_of_nonneg_left (compactCharge_nn hf hr _ _ _ _ _ _ _ _))
  refine ⟨fun _ => 0,⟨integrable_zero _ _ _,?_⟩,?_⟩
  · rw [integral_zero]
    exact compactPrice_nn hf hs hg.size hb.upper_pos hk _ _ _ _
  filter_upwards with v
  rw [hw',abs_zero,mul_zero,zero_add]
  exact remoteCharge_nn hf.basic hr hg.size _ _ _ _

theorem masked_bound (hf : Stock f ν₀ X B P M δ)
    (hs : Separation K A L r) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hk : 0 < κ₀) (hF : Floor f X κ₀) (hx : ‖x‖ ≤ X) (hh : ‖h‖ ≤ r)
    (hξ : 0 < ξ) (hξ' : ξ < 1-ν₀) :
    r^ν₀ * (gate X x * (∫ p, masked b L A r γ (gap r h) f x x p)) ≤
      compactAllowance ν₀ G D L A M δ ξ κ₀ r + remoteAllowance ν₀ G r B M := by
  have he := (residual_expected hf hs hb hg hγ hk hF hx hh hξ hξ').le
  have hr := hs.positive
  rw [integral_const_mul] at he
  rw [shifted_identity hg hγ hf.toSlice hr]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ r^ν₀)) he
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (gate_nn _ _)).trans ?_
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _)).trans abs_integral_le_integral_abs

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
