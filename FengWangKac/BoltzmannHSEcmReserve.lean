import FengWangKac.BoltzmannHSEcmDamping

/-! # Damping and the averaged return term for frozen grazing collisions -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}
theorem release (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hp : Probe r ψ) (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hw : w ∈ background x) (hX : X = 1+‖x‖)
    (hs : 0 < K*r) (ht : 2*(K*r) ≤ 1) :
    (∫ σ, ribbon b (incoming (x,w)) (K*r) σ * step (1+‖x‖) ψ f x w σ ∂surface) ≤
      beam b (K*r) X (aim r f x) x w - loss l ν₀ K r Z x w := by
  let e := incoming (x,w)
  have h₀ := background_geometry hw
  have hi := step_ribbon hg hp hf (1+‖x‖) x w hs
  have hj := channels_price hg hs (aim_meas hf r x) (aim_mem hf r x) x w
  have hk := (ribbon_bound hg e hs).integrable.mul_const Z
  rw [beam,cutoff,if_pos (show ‖x-w‖ ≤ 8*X by rw [hX]; exact h₀.2.2),one_mul,
    loss,indicator_of_mem hw]
  refine le_trans ?_ (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right (band_lower hb hs ht e) hZ'))
  rw [← integral_mul_const,← integral_sub hj.integrable hk]
  refine integral_mono hi (hj.integrable.sub hk) fun σ => ?_
  change ribbon b e (K*r) σ * step (1+‖x‖) ψ f x w σ ≤
    ribbon b e (K*r) σ * aim r f x (shift (x,w) σ) - ribbon b e (K*r) σ * Z
  rw [← mul_sub,hZ,step,gate_unit,one_mul]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub ((le_abs_self _).trans (hp.le hf _)) le_rfl) (ribbon_nn _ _ _ _)

theorem grazing_price (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hx : ∀ y, sample ψ f y ≤ sample ψ f x) (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hκ : 0 < κ) (hw : ‖w‖ ≤ 10 → κ ≤ f w)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (ht : 2*(K*r) ≤ 1) :
    f w * grazing b γ (A*r/‖x-w‖) ψ f x w ≤
      (κ/(8*X)^3)*(beam b (K*r) X (aim r f x) x w - loss l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hr := hp.radius
  have hs : 0 < K*r := by positivity
  have hD : 0 ≤ κ/(8*X)^3 := by positivity
  by_cases hh : w ∈ background x
  · have h₀ := background_geometry hh
    have h₁ : 2*(K*r) ≤ A*r/‖x-w‖ := by
      rw [le_div_iff₀ (zero_lt_one.trans_le h₀.2.1)]
      have h₂ : ‖x-w‖ ≤ 8*X := by rw [hX]; exact h₀.2.2
      linarith only [mul_le_mul_of_nonneg_left h₂ hs.le,mul_le_mul_of_nonneg_right hA hr.le]
    exact (reserved hg hf hp hx hs h₁ hD (background_weight hh hX hκ hγ hw)).trans
      (mul_le_mul_of_nonneg_left (release hb hg hf hp hZ hZ' hh hX hs ht) hD)
  rw [loss,indicator_of_notMem hh,sub_zero]
  exact (mul_nonpos_of_nonneg_of_nonpos (hf.nonneg w) (grazing_sign hx _ _ _ _)).trans
    (mul_nonneg hD (beam_nn (fun _ => (aim_mem hf _ _ _).1) _ _ _ _ _))

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
