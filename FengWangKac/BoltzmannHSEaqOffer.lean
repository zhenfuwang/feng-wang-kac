import FengWangKac.BoltzmannHSEaqGap

/-! # Dilation estimates for the positive and signed probes -/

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

theorem smooth_joint (hf : Density f) (hp : Probe r ψ) (x : Velocity) (t : ℝ) :
    Integrable (fun p : Pair => bump ‖p.1‖ * (ψ (p.2-(x-t • p.1))*f p.2)) := by
  have hm : Continuous (fun p : Pair => ψ (p.2-(x-t • p.1))) :=
    hp.cont.comp (by fun_prop)
  refine (ring_int.mul_prod hf.integrable).mono'
    ((bump_cont.measurable.comp measurable_fst.norm).mul
      (hm.measurable.mul (hf.measurable.comp measurable_snd))).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (bump_mem _).1,Real.norm_of_nonneg
    (hf.nonneg _),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hf.nonneg _) (hp.bound _))
    (bump_mem _).1

theorem smooth_offer (hf : Density f) (hp : Probe r ψ) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hh : ∀ t ∈ Icc (K*r/4) (K*r), ∀ y, average ψ y t ≤ C)
    (hz : ∀ t ∈ Icc (K*r/4) (K*r), ∀ y, 4*K*r ≤ ‖y‖ → average ψ y t = 0)
    (X : ℝ) (x : Velocity) :
    Offer X K r (2*C*tapered X (cone (8*K*r)) f x) ψ f x := by
  have hr := hp.radius
  have hs : 0 < 8*K*r := by positivity
  intro t ht
  rw [tapered,mul_left_comm (2*C)]
  apply mul_le_mul_of_nonneg_left _ (gate_nn _ _)
  have hi := smooth_joint hf hp x t
  unfold smoothed sample
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_mono hi.integral_prod_right
    (((probe_cone hs).int hf x).const_mul (2*C)) fun v => ?_
  dsimp only
  simp_rw [← mul_assoc,integral_mul_const,show ∀ z, v-(x-t • z) = v-x+t • z by intro; abel]
  change average ψ (v-x) t * f v ≤ _ * f v
  apply mul_le_mul_of_nonneg_right _ (hf.nonneg _)
  rcases le_total (4*K*r) ‖v-x‖ with hv|hv
  · rw [hz t ht (v-x) hv]
    exact mul_nonneg (by positivity) (cone_mem hs _).1
  have hc := cone_lower hs (by linarith : 2*‖v-x‖ ≤ 8*K*r)
  exact (hh _ ht _).trans (by linarith only [mul_le_mul_of_nonneg_left hc hC])

theorem cone_offer (hf : Density f) (hr : 0 < r) (hK : 1 ≤ K) (X : ℝ) (x : Velocity) :
    Offer X K r (2*(blurCost / K^3)*tapered X (cone (8*K*r)) f x) (cone r) f x := by
  have hB := blurCost_pos
  refine smooth_offer hf (probe_cone hr) hK (by positivity)
    (fun _ ht y => blur_mass hr hK ht.1 y) ?_ X x
  intro t ht y hy
  have h₀ : 3*K*r ≤ ‖y‖ := by linarith [mul_pos (zero_lt_one.trans_le hK) hr]
  change (∫ z, blur r t y z) = 0
  simp [blur_zero hr ht hK h₀]

theorem gap_offer (hf : Density f) (hr : 0 < r) (hK : 1 ≤ K) (hh : ‖h‖ ≤ r)
    (X : ℝ) (x : Velocity) :
    Offer X K r (2*(blurCost / K^3*(8/K))*tapered X (cone (8*K*r)) f x)
      (gap r h) f x := by
  have hB := blurCost_pos
  refine smooth_offer hf (probe_gap hr hh) hK (by positivity) (fun t ht y => ?_) ?_ X x
  · rw [average_gap hr]
    exact blur_gap hr hK ht.1 hh y
  intro t ht y hy
  have hw := le_mul_of_one_le_left hr.le hK
  have h₀ : 3*K*r ≤ ‖y‖ := by linarith
  have h₁ : 3*K*r ≤ ‖y-h‖ := by linarith [norm_sub_norm_le y h]
  rw [average_gap hr]
  simp [blur_zero hr ht hK h₀,blur_zero hr ht hK h₁]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
