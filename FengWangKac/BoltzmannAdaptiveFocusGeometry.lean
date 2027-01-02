import FengWangKac.BoltzmannRibbonPatchMotion

/-! # The location of a high peak and enlargement of the damping region -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

open RibbonPatch

theorem position (hm : Mass f κ K) (hr : 0 < r) (hQ : 0 < Q)
    (hn : 1 ≤ n) (hε : 0 < ε) (hx : Peak n (Q*r) r y f x)
    (hz : ε*r^κ ≤ maximum n (Q*r) r y f) :
    ε*r^κ ≤ sample (CapMass.cap r) f x ∧ ε/K ≤ shade n (Q*r) y x ∧
      ‖x-y‖ ≤ max 1 (K/ε)*Q*r := by
  have ha := mul_pos hQ hr
  have hs := shade_pos ha n x y
  rw [hx.eq] at hz
  have h₁ : ε/K ≤ shade n (Q*r) y x := by
    rw [div_le_iff₀ hm.pos]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr κ)
    rw [mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left (hm.cap hr x) hs.le)
  refine ⟨hz.trans (focused_le hm.density ha n r x y),h₁,?_⟩
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (x-y))).trans
    (shade_decay ha hn x y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right 1 (K/ε)) hQ.le) hr.le)
  have hK := hm.pos
  field_simp at h₂ ⊢
  linarith only [h₂]

theorem enlarge (h : Wide G H K ν₀ J ξ A L Q c)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hK : 0 ≤ K) (hν : 0 < ν₀)
    (he : Q ≤ M) : Wide G H K ν₀ J ξ A L M c := by
  refine ⟨⟨h.large,h.cover,h.far,h.focus.trans he,h.discount,?_⟩,h.wide⟩
  refine le_trans ?_ h.absorb
  have hq : 0 < Q := by linarith [h.focus,h.far,h.large]
  have ha : 0 < A := by linarith [h.large]
  unfold fee
  exact sub_le_sub (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hq he (neg_nonpos.mpr hν.le)) (by positivity)))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha.le hq he) (by positivity))) le_rfl

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
