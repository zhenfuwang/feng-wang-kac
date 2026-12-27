import FengWangKac.SharpSobolevKernel

/-! # Distributional first and second derivatives under convolution -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}

def WeakDerivative (u g : Velocity → ℝ) (p : Velocity) : Prop :=
  LocallyIntegrable g volume ∧ ∀ ψ : Velocity → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ z, D p ψ z * u z) = -(∫ z, ψ z * g z)

/-- The gradient and Hessian are specified in the distributional sense.
The weighted bounds on the two fields hold almost everywhere. -/
structure WeakLog (J K : ℝ) (u : Velocity → ℝ) (a : Velocity → Velocity)
    (b : Velocity → Velocity →L[ℝ] Velocity) : Prop where
  first : ∀ p, WeakDerivative u (fun z => ⟪a z,p⟫_ℝ) p
  second : ∀ p q, WeakDerivative (fun z => ⟪a z,p⟫_ℝ) (fun z => ⟪b z q,p⟫_ℝ) q
  grad : ∀ᵐ z ∂volume, ‖a z‖ ≤ J * bracket z
  hess : ∀ᵐ z ∂volume, ‖b z‖ ≤ K * bracket z^2

theorem WeakDerivative.move (h : WeakDerivative u g p)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x : Velocity) :
    convolve (D p k) u x = convolve k g x := by
  have hi := h.2 (shift k x) (shift_smooth hk x)
    (HasCompactSupport.of_support_subset_isCompact
      (hc.isCompact.image (show Continuous (fun y => x-y) from continuous_const.sub continuous_id))
      (by
        intro y hy
        exact ⟨x-y,subset_tsupport k hy,sub_sub_cancel x y⟩))
  rw [shift_deriv hk] at hi
  simpa only [Pi.neg_apply,neg_mul,integral_neg,neg_inj,shift,convolve] using hi

theorem WeakLog.first_convolution (h : WeakLog J K u a b) (hu : Continuous u)
    (n : ℕ) (x p : Velocity) :
    D p (convolve (kernel n) u) x = convolve (kernel n) (fun z => ⟪a z,p⟫_ℝ) x := by
  rw [convolve_deriv (regular n) (compact n) hu]
  exact (h.first p).move (regular n) (compact n) x

theorem WeakLog.second_convolution (h : WeakLog J K u a b) (hu : Continuous u)
    (n : ℕ) (x p q : Velocity) :
    D q (D p (convolve (kernel n) u)) x =
      convolve (kernel n) (fun z => ⟪b z q,p⟫_ℝ) x := by
  rw [convolve_deriv (regular n) (compact n) hu,
    convolve_deriv (smooth_D (regular n) p) ((compact n).fderiv_apply ℝ p) hu]
  have he : D q (D p (kernel n)) = D p (D q (kernel n)) := by
    funext y
    exact D_comm (regular n).contDiffAt q p
  rw [he,(h.first p).move (smooth_D (regular n) q) ((compact n).fderiv_apply ℝ q)]
  exact (h.second p q).move (regular n) (compact n) x

theorem convolution_bound (hg : LocallyIntegrable g volume) (n : ℕ)
    (hx : ∀ᵐ z ∂volume, z ∈ closedBall x (radius n) → |g z| ≤ B) :
    |convolve (kernel n) g x| ≤ B := by
  have ha := (shift_smooth (regular n) x).continuous
  have hb := shift_compact n x
  have hi : Integrable (fun z => kernel n (x-z)*g z) :=
    hg.integrable_smul_left_of_hasCompactSupport ha hb
  have hj := (ha.integrable_of_hasCompactSupport (μ := volume) hb).mul_const B
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs hj ?_).trans_eq ?_)
  · filter_upwards [hx] with z hz
    rw [abs_mul,abs_of_nonneg (nonneg _ _)]
    by_cases he : kernel n (x-z) = 0
    · simp [shift,he]
    exact mul_le_mul_of_nonneg_left (hz (shift_support n x he)) (nonneg _ _)
  rw [integral_mul_const,shift_mass,one_mul]

end FengWangKac.Sharp.Sobolev
