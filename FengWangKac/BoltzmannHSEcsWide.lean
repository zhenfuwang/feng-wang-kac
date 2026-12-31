import FengWangKac.BoltzmannHSEcnEstimate
import FengWangKac.BoltzmannHSEcrWindow

/-! # Separating local and remote returns in the large-angle region -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Kato
namespace InteriorTrace
open Frozen

variable {F₀ : Velocity → ℝ} {Q N₀ B₀ R₀' H₀ θ₀ ξ₀ ν V E E₀ F₁ G₀ U₀ : ℝ}
theorem two_ball (hf : Density f) (h₁ : (∫ v in closedBall (origin x w σ) (16*r), f v) ≤ Z)
    (h₂ : (∫ v in closedBall x (16*r), f v) ≤ Z) :
    Expected volume (fun v => twoBalls r f x w v σ) (Z+Z) := by
  have hh (y) (h : (∫ v in closedBall y (16*r), f v) ≤ Z) :
      Expected volume ((closedBall y (16*r)).indicator f) Z :=
    ⟨hf.integrable.indicator measurableSet_closedBall,
      (integral_indicator measurableSet_closedBall).trans_le h⟩
  exact (hh _ h₁).add (hh _ h₂)

theorem twin_price (hb : Charges b ν₀ G) (hf : Density f)
    (hs : 0 < s) (ht : 0 < t)
    (hc : ∀ y, ‖y-x‖ ≤ 2*‖x-w‖*t → (∫ v in closedBall y (16*r), f v) ≤ E)
    (hd : ∀ y, (∫ v in closedBall y (16*r), f v) ≤ U)
    (γ : ℝ) :
    Expected (surface.prod volume) (twin b γ r s f x w)
      (128*‖x-w‖^γ * E * (G*s^(-ν₀)) + 128*‖x-w‖^γ * U * (G*t^(-ν₀))) := by
  have hx := hc x (by rw [sub_self,norm_zero]; positivity)
  have hE : 0 ≤ E := (integral_nonneg hf.nonneg).trans hx
  have hU : 0 ≤ U := (integral_nonneg hf.nonneg).trans (hd x)
  have h₁ := (hb.long (incoming (x,w)) hs).scale (show 0 ≤ 128*‖x-w‖^γ*E by positivity)
  have h₂ := (hb.long (incoming (x,w)) ht).scale (show 0 ≤ 128*‖x-w‖^γ*U by positivity)
  refine Fisher.Temporal.joint (twin_meas hf _ _ _ _ _ _)
    (fun z => mul_nonneg (mul_nonneg (by positivity) (wide_nn _ _ _ _))
      (twoBalls_nn hf _ _ _ _ _)) (h₁.add h₂) (ae_of_all _ fun σ => ?_)
  let e := incoming (x,w)
  have hh : 0 ≤ 64*‖x-w‖^γ*wide b e s σ :=
    mul_nonneg (by positivity) (wide_nn _ _ _ _)
  have ho := (two_ball (x := x) (w := w) (σ := σ) hf (hd _) (hd x)).scale hh
  by_cases h : ‖origin x w σ-x‖ ≤ 2*‖x-w‖*t
  · refine ((two_ball hf (hc _ h) hx).scale hh).trans (le_add_of_le_of_nonneg ?_
      (mul_nonneg (by positivity) (wide_nn _ _ _ _)))
    unfold e
    exact le_of_eq (by ring)
  have he : wide b e s σ ≤ wide b e t σ := by
    by_cases hz : wide b e s σ = 0
    · exact hz.trans_le (wide_nn _ _ _ _)
    have hp := wide_of_ne hz
    have he := origin_gap (hb.folded _ hp.2).1
    have hi : t < bend e σ := lt_of_not_ge fun hu => h (he.trans
      (mul_le_mul_of_nonneg_left hu (by positivity)))
    rw [wide,wide,if_pos hp.1,if_pos hi]
  refine ho.trans (le_add_of_nonneg_of_le (mul_nonneg (by positivity) (wide_nn _ _ _ _)) ?_)
  unfold e at *
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 128*‖x-w‖^γ*U by positivity)]

theorem wide_rate (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hs : 0 < s) (ht : 0 < t)
    (hc : ∀ y, ‖y-x‖ ≤ 2*‖x-w‖*t → (∫ v in closedBall y (16*r), f v) ≤ E)
    (hu : ∀ y, (∫ v in closedBall y (16*r), f v) ≤ U) :
    Expected volume (fun v => |f v * portion (major b s) γ ψ x (v,w)|)
      (128*‖x-w‖^γ * E * (G*s^(-ν₀)) + 128*‖x-w‖^γ * U * (G*t^(-ν₀))) := by
  have hi := twin_price hb hf hs ht hc hu γ
  have he : Expected volume (fun v => ∫ σ, twin b γ r s f x w (σ,v) ∂surface)
      (128*‖x-w‖^γ * E * (G*s^(-ν₀)) + 128*‖x-w‖^γ * U * (G*t^(-ν₀))) :=
    ⟨hi.integrable.integral_prod_right,(integral_prod_symm _ hi.integrable).symm.trans_le hi.le⟩
  have hm : Measurable (fun v => portion (major b s) γ ψ x (v,w)) :=
    ((major_part b s).measurable hp γ x).comp (measurable_id.prodMk measurable_const)
  refine he.mono_ae (hf.measurable.mul hm).abs (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [hi.integrable.prod_left_ae] with v hv
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  let F := fun σ => major b s (v,w) σ * swing γ ψ x (v,w) σ
  change |f v * (∫ σ, F σ ∂surface)| ≤ _
  rw [← (turn_preserving U).integral_comp' F,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hv (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.nonneg _)]
  exact wide_point hb hf hp hd hγ hU hV s σ

end InteriorTrace
end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
