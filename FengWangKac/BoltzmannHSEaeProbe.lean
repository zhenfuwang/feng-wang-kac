import FengWangKac.BoltzmannHSEaeTest

/-! # Translations of probes and compact weighted maxima -/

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

def sample (ψ f : Velocity → ℝ) (x : Velocity) := ∫ v, ψ (v-x)*f v

def localized (X : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) :=
  localizer X x * sample ψ f x

theorem Probe.int (h : Probe r ψ) (hf : Density f) (x : Velocity) :
    Integrable (fun v => ψ (v-x)*f v) := by
  exact hf.integrable.bdd_mul (h.cont.comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable
    ⟨1,fun v => (Real.norm_eq_abs _).trans_le (h.bound _)⟩

theorem sample_nn (hf : Density f) (hr : 0 < r) (x : Velocity) :
    0 ≤ sample (cone r) f x :=
  integral_nonneg fun _ => mul_nonneg (cone_mem hr _).1 (hf.nonneg _)

theorem Probe.le (h : Probe r ψ) (hf : Density f) (x : Velocity) :
    |sample ψ f x| ≤ ∫ v in closedBall x (2*r), f v := by
  rw [sample,← integral_indicator measurableSet_closedBall]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono (h.int hf x).abs (hf.integrable.indicator measurableSet_closedBall) fun v => ?_)
  by_cases hv : v ∈ closedBall x (2*r)
  · rw [indicator_of_mem hv,abs_mul,abs_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_left (hf.nonneg _) (h.bound _)
  rw [indicator_of_notMem hv]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [h.zero _ (le_of_not_ge hv),zero_mul,abs_zero]

theorem below_cone (hf : Density f) (hr : 0 < r) (hs : 2*s ≤ r) (x : Velocity) :
    (∫ v in closedBall x s, f v) ≤ 2*sample (cone r) f x := by
  rw [sample,← integral_const_mul,← integral_indicator measurableSet_closedBall]
  refine integral_mono (hf.integrable.indicator measurableSet_closedBall)
    (((probe_cone hr).int hf x).const_mul _) fun v => ?_
  by_cases hv : v ∈ closedBall x s
  · rw [indicator_of_mem hv]
    have hy : ‖v-x‖ ≤ s := by simpa only [mem_closedBall,dist_eq_norm] using hv
    rw [← mul_assoc]
    have he := cone_lower hr (show 2*‖v-x‖ ≤ r by linarith)
    exact le_mul_of_one_le_left (hf.nonneg _) (by linarith)
  rw [indicator_of_notMem hv]
  exact mul_nonneg (by norm_num) (mul_nonneg (cone_mem hr _).1 (hf.nonneg _))

theorem Probe.sample_dist (h : Probe r ψ) (hf : Density f) (hg : Density g) (x : Velocity) :
    |sample ψ f x-sample ψ g x| ≤ velocityL1 f g := by
  rw [sample,sample,← integral_sub (h.int hf x) (h.int hg x)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((h.int hf x).sub (h.int hg x)).abs
      (hf.integrable.sub hg.integrable).abs fun v => ?_)
  dsimp only
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.bound _)

theorem Probe.sample_shift (h : Probe r ψ) (hf : Density f) (x y : Velocity) :
    |sample ψ f x-sample ψ f y| ≤ 2*‖x-y‖/r := by
  rw [sample,sample,← integral_sub (h.int hf x) (h.int hf y)]
  have h₀ := (h.int hf x).sub (h.int hf y)
  refine abs_integral_le_integral_abs.trans (le_trans
    (integral_mono h₀.abs (hf.integrable.const_mul (2*‖x-y‖/r)) ?_) ?_)
  · intro v
    dsimp only
    rw [← sub_mul,abs_mul,abs_of_nonneg (hf.nonneg _)]
    refine mul_le_mul_of_nonneg_right ((h.lip _ _).trans_eq ?_) (hf.nonneg _)
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
  rw [integral_const_mul,hf.mass,mul_one]

theorem Probe.sample_cont (h : Probe r ψ) (hf : Density f) : Continuous (sample ψ f) := by
  have hr := h.radius
  apply LipschitzWith.continuous (K := ⟨2/r,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm]
  exact (h.sample_shift hf x y).trans_eq (by change _ = 2/r*_; ring)

def Peak (X ν₀ r : ℝ) (f : Velocity → ℝ) (M : ℝ) : Prop :=
  ∀ y, localized X (cone r) f y ≤ M*r^(2+ν₀)

structure Contact (X : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) : Prop where
  inside : ‖x‖ ≤ X
  top : ∀ y, localized X ψ f y ≤ localized X ψ f x

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
