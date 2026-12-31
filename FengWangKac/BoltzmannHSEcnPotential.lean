import FengWangKac.BoltzmannHSEcnEvent

/-! # The cost of outer deflections and the loss on a bounded background ball -/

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
theorem potential_int (hf : Density f) (hd : 0 < d) (hγ : γ ≤ 0) (x : Velocity) :
    IntegrableOn (fun w => ‖x-w‖^γ*f w) (closedBall x d)ᶜ := by
  have hm : Measurable (fun w => ‖x-w‖^γ*f w) :=
    ((measurable_const.sub measurable_id).norm.pow_const _).mul hf.measurable
  refine (hf.integrable.integrableOn.const_mul (d^γ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hw
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hw
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd hw.le hγ) (hf.nonneg _)

def negative (l ν₀ : ℝ) := (π*4/3*(1/2:ℝ)^3)*bandFloor l ν₀

theorem negative_pos (hl : 0 < l) (ν₀ : ℝ) : 0 < negative l ν₀ :=
  mul_pos (by positivity) (bandFloor_pos hl _)

theorem loss_formula (hd : d < 1) (l ν₀ K r Z : ℝ) (x : Velocity) :
    (∫ w in (closedBall x d)ᶜ, loss l ν₀ K r Z x w) =
      negative l ν₀ * (K*r)^(-ν₀) * Z := by
  have he : (∫ w in closedBall x d, loss l ν₀ K r Z x w) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
    have hh : w ∉ background x := fun h =>
      hd.not_ge ((background_geometry h).2.1.trans hw)
    exact indicator_of_notMem hh _
  have hi := integral_add_compl (s := closedBall x d) measurableSet_closedBall (loss_int l ν₀ K r Z x)
  rw [he,zero_add] at hi
  rw [hi,loss,background,integral_indicator measurableSet_closedBall,setIntegral_const,
    smul_eq_mul,volume_velocity_ball _ (by norm_num),negative]
  ring

theorem price_nn (hB : 1 ≤ B) (hG : 1 ≤ G) (hA : 2 ≤ A) (hL : 16*A ≤ L) (ν₀ : ℝ) :
    0 ≤ variationCost B G A L ν₀ := by
  have hl : 0 < L := by linarith
  unfold variationCost
  positivity

theorem contact_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hx : ∀ y, sample ψ f y ≤ sample ψ f x) (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hκ : 0 < κ) (hw : ‖w‖ ≤ 10 → κ ≤ f w)
    (hB : 1 ≤ B) (hc : ∀ y, ∀ a ≥ (1:ℝ), (∫ v in closedBall y (a*r), f v) ≤ B*a^3*Z)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (ht : 2*(K*r) ≤ 1)
    (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ ψ f x w) ≤
      (variationCost B G A L ν₀*Z) * (‖x-w‖^(γ+ν₀)*f w) +
      (κ/(8*X)^3*r^ν₀)*(beam b (K*r) X (aim r f x) x w - loss l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hA' : 2 ≤ A := by linarith [one_le_mul_of_one_le_of_one_le hX' hK]
  have hi := mul_le_mul_of_nonneg_right
    (error hg hf hp hb.exponent.1 hγ hB hZ' hc hA' hL hd) (hf.nonneg w)
  have hj := mul_le_mul_of_nonneg_left
    (grazing_price hb hg hγ hf hp hx hZ hZ' hX hκ hw hK hA ht)
    (Real.rpow_nonneg hp.radius.le ν₀)
  linarith only [hi,hj]

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
