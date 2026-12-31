import FengWangKac.BoltzmannHSEckWide

/-! # Integration of the reflected two-ball estimate over arbitrary densities -/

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
namespace Frozen
def twin (b : Angular) (γ r s : ℝ) (f : Velocity → ℝ) (x w : Velocity)
    (z : Direction × Velocity) :=
  (64*‖x-w‖^γ * wide b (incoming (x,w)) s z.1) * twoBalls r f x w z.2 z.1

theorem twin_meas (hf : Density f) (b : Angular) (γ r s : ℝ) (x w : Velocity) :
    Measurable (twin b γ r s f x w) := by
  have h₁ : Measurable (fun z : Direction × Velocity => twoBalls r f x w z.2 z.1) :=
    by
      have hm := (twoBalls_meas hf r x w).comp
        (show Measurable (fun z : Direction × Velocity => (z.2,z.1)) from
          measurable_snd.prodMk measurable_fst)
      simpa only [Function.comp_def,Function.uncurry_apply_pair] using hm
  have h₂ : Measurable (fun z : Direction × Velocity => wide b (incoming (x,w)) s z.1) :=
    (wide_meas b (incoming (x,w)) s).comp measurable_fst
  unfold twin
  exact (measurable_const.mul h₂).mul h₁

theorem twin_price (hb : Charges b ν₀ G) (hf : Density f)
    (hc : ∀ y, (∫ v in closedBall y (16*r), f v) ≤ Z) (hs : 0 < s)
    (γ : ℝ) (x w : Velocity) :
    Expected (surface.prod volume) (twin b γ r s f x w)
      (128*‖x-w‖^γ * Z * (G*s^(-ν₀))) := by
  have hZ : 0 ≤ Z := (integral_nonneg hf.nonneg).trans (hc x)
  have he := (hb.long (incoming (x,w)) hs).scale (show 0 ≤ 128*‖x-w‖^γ*Z by positivity)
  refine Fisher.Temporal.joint (twin_meas hf _ _ _ _ _ _)
    (fun z => mul_nonneg (mul_nonneg (by positivity) (wide_nn _ _ _ _))
      (twoBalls_nn hf _ _ _ _ _)) he (ae_of_all _ fun σ => ?_)
  exact ((twoBalls_price hf hc x w σ).scale
    (mul_nonneg (by positivity : 0 ≤ 64*‖x-w‖^γ) (wide_nn b (incoming (x,w)) s σ))).trans
    (le_of_eq (by ring))

theorem wide_rate (hb : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hc : ∀ y, (∫ v in closedBall y (16*r), f v) ≤ Z) (hs : 0 < s) :
    Expected volume (fun v => |f v * portion (major b s) γ ψ x (v,w)|)
      (128*‖x-w‖^γ * Z * (G*s^(-ν₀))) := by
  have hi := twin_price hb hf hc hs γ x w
  have he : Expected volume (fun v => ∫ σ, twin b γ r s f x w (σ,v) ∂surface)
      (128*‖x-w‖^γ * Z * (G*s^(-ν₀))) :=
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

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
