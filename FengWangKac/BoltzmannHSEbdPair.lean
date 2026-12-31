import FengWangKac.BoltzmannHSEbdTaylor

/-! # Uniform angular estimate for the symmetrized smooth probe -/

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

theorem speed_factor (hγ : γ = -2-2*ν₀) (hs : 0 < s) :
    s^γ * (s^2) = s^(-(2*ν₀)) := by
  rw [show s^2 = s^(2:ℝ) by norm_num,← Real.rpow_add hs,
    show γ+2 = -(2*ν₀) by linarith]

theorem paired_action (hγ : γ = -2-2*ν₀) (hr : 0 < r) (hv : ‖p.1-x‖ ≤ L*r)
    (hw : ‖p.2-x‖ ≤ L*r) (b : Angular) (σ : Direction) :
    action b γ (smooth r) x p σ + action b γ (smooth r) x p.swap (-σ) ≤
      (64*L^2/r^2 * speed p^(-(2*ν₀))) *
      (b (dot (incoming p) σ) * bend (incoming p) σ) := by
  have hs := speed_nonneg p
  have h₀ := b.nonneg (dot (incoming p) σ)
  have h₁ := bend_nn (incoming p) σ
  rcases hs.eq_or_lt with hz|hz
  · have hA (q : Pair) (hq : speed q = 0) (e : Direction) :
        action b γ (smooth r) x q e = 0 := by
      simp [action,swing,move,gain,outgoing_shift,shift,hq]
    rw [hA _ hz.symm,hA _ (by rw [speed_swap]; exact hz.symm),zero_add]
    positivity
  have he : dot (incoming p.swap) (-σ) = dot (incoming p) σ := cosine_swap hz.ne' σ
  rw [action,action,swing,swing,speed_swap,he,← mul_add,← mul_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pair_square hr hv hw σ) (Real.rpow_nonneg hz.le γ)) h₀).trans_eq ?_
  rw [← speed_factor hγ hz]
  ring

theorem paired_effect (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hr : 0 < r) (hv : ‖p.1-x‖ ≤ L*r) (hw : ‖p.2-x‖ ≤ L*r) :
    effect b γ (smooth r) x p + effect b γ (smooth r) x p.swap ≤
      (64*L^2/r^2 * speed p^(-(2*ν₀)))*G := by
  let U : Orthogonal := LinearIsometryEquiv.neg ℝ
  have ht := turn_preserving U
  have hi := hb.action_int (smooth_probe hr) γ x p
  have hj : Integrable (fun σ => action b γ (smooth r) x p.swap ((turn U) σ)) surface :=
    (ht.integrable_comp_emb (turn U).measurableEmbedding).mpr
    (hb.action_int (smooth_probe hr) γ x p.swap)
  have hs := speed_nonneg p
  have hh := (hb.linear (incoming p)).scale
    (by positivity : 0 ≤ 64*L^2/r^2 * speed p^(-(2*ν₀)))
  rw [effect,effect,← ht.integral_comp' (action b γ (smooth r) x p.swap),
    ← integral_add hi hj]
  exact (integral_mono (hi.add hj) hh.integrable fun σ =>
    paired_action hγ hr hv hw b σ).trans hh.le

theorem paired_tested (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Density f) (hr : 0 < r) (hv : ‖v-x‖ ≤ L*r) (hw : ‖w-x‖ ≤ L*r) :
    tested b γ (smooth r) f x (v,w) + tested b γ (smooth r) f x (w,v) ≤
      (64*L^2*G/r^2) * f v * kernel f v (2*ν₀) w := by
  have he := paired_effect (p := (v,w)) hb hγ hr hv hw
  change f v * f w * effect b γ (smooth r) x (v,w) +
    f w * f v * effect b γ (smooth r) x (w,v) ≤ _
  rw [mul_comm (f w) (f v),← mul_add]
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg (hf.nonneg v) (hf.nonneg w))).trans_eq ?_
  rw [kernel,norm_sub_rev]
  change f v * f w * (64*L^2/r^2 * ‖v-w‖^(-(2*ν₀)) * G) = _
  ring

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
