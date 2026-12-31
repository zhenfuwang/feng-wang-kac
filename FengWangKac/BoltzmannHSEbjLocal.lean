import FengWangKac.BoltzmannHSEbjPartner

/-! # The near interaction for any signed probe with a local growth envelope -/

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

theorem partner_tested (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hg : BallGrowth f v 0 M α)
    (hv : v ∈ closedBall x (16*L*r)) (hM : 0 ≤ M) (hL : 1 ≤ L) (ha : 1+2*ν₀ < α) :
    Expected (volume.restrict (closedBall x (L*r)))
      (fun w => |r^ν₀ * tested b γ ψ f x (v,w)|)
      (f v * G * amount M α ν₀ L r) := by
  have hi := (close_partner hf.basic hg hv hM hL hp.radius hf.positive ha hγ).scale
    (mul_nonneg (hf.basic.nonneg v) (zero_le_one.trans hb.size))
  refine hi.mono (measurable_const.mul ((tested_meas hf.basic b γ hp x).comp
    (measurable_const.prodMk measurable_id))).abs (fun _ => abs_nonneg _) ?_
  intro w
  have hr := hp.radius
  rw [tested,abs_mul,abs_mul,abs_of_nonneg (hf.basic.pair_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ r^ν₀)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hb.effect_bound hp γ x (v,w)) (hf.basic.pair_nonneg _))
    (by positivity : 0 ≤ r^ν₀)).trans_eq (by unfold product; dsimp; ring)

theorem partner_absolute (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hM : 0 ≤ M)
    (hg : ∀ v, ‖v‖ ≤ X+1 → BallGrowth f v 0 M α) (ha : 1+2*ν₀ < α)
    (hL : 1 ≤ L) (hx : ‖x‖ ≤ X) (hs : 16*L*r ≤ 1) :
    Expected (volume.prod (volume.restrict (closedBall x (L*r))))
      (fun p => |r^ν₀ * tested b γ ψ f x p|)
      ((∫ v in closedBall x (16*L*r), f v) * G * amount M α ν₀ L r) := by
  let A := closedBall x (16*L*r)
  have hi : Expected volume (fun v => A.indicator f v * G * amount M α ν₀ L r)
      ((∫ v in A, f v) * G * amount M α ν₀ L r) :=
    ⟨((hf.basic.integrable.indicator measurableSet_closedBall).mul_const _).mul_const _,
      by rw [integral_mul_const,integral_mul_const,integral_indicator measurableSet_closedBall]⟩
  refine Fisher.Temporal.joint (measurable_const.mul (tested_meas hf.basic b γ hp x)).abs
    (fun _ => abs_nonneg _) hi (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ A
  · rw [indicator_of_mem hv]
    refine partner_tested hb hγ hf hp (hg v ?_) hv hM hL ha
    rw [show A = closedBall x (16*L*r) from rfl,mem_closedBall,dist_eq_norm] at hv
    linarith [norm_sub_norm_le v x]
  rw [indicator_of_notMem hv,zero_mul,zero_mul]
  have he : (fun w => |r^ν₀ * tested b γ ψ f x (v,w)|)
      =ᵐ[volume.restrict (closedBall x (L*r))] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    rw [tested_support hb.folded hp hL γ hw hv,mul_zero,abs_zero]
  exact ⟨(integrable_zero _ _ _).congr he.symm,(integral_congr_ae he).trans_le (by simp)⟩

theorem partner_reaction (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (hc : Cap f X r B Z) (hM : 0 ≤ M)
    (hg : ∀ v, ‖v‖ ≤ X+1 → BallGrowth f v 0 M α) (ha : 1+2*ν₀ < α)
    (hL : 1 ≤ L) (hx : ‖x‖ ≤ X) (hs : 32*L*r ≤ √r) (hu : √r ≤ 1) :
    r^ν₀ * (∫ w in closedBall x (L*r), f w * reaction b γ X ψ f x w) ≤
      near_cost L G * amount M α ν₀ L r * Z := by
  have hr := hp.radius
  have hG := hb.size
  have hi := partner_absolute hb hγ hf hp hM hg ha hL hx (by linarith [Real.sqrt_nonneg r])
  have hh := from_abs (measurable_const.mul (tested_meas hf.basic b γ hp x))
    hi.integrable
  have ht := (le_abs_self _).trans (abs_integral_le_integral_abs.trans hi.le)
  rw [integral_prod_symm _ hh] at ht
  simp_rw [reaction_eq,integral_const_mul]
  rw [mul_left_comm]
  simp_rw [integral_const_mul] at ht
  refine (mul_le_mul_of_nonneg_left ht (gate_nn X x)).trans ?_
  have hn := amount_nn hM ha hL hr
  have hk := hc.remote hf (by linarith : 1 ≤ 16*L) (by linarith) x
  rw [← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (zero_le_one.trans hG)) hn).trans_eq (by unfold near_cost; ring)

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
