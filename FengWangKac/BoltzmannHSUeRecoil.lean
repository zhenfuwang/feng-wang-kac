import FengWangKac.BoltzmannHSUeAverage

/-! # Control of a directional difference by transverse averaging -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def decrement (f : Velocity → ℝ) (v : Velocity) (t : ℝ) (w : Velocity) := f v - f (v+t • w)

theorem dec_cont (hf : Continuous f) (v : Velocity) (t : ℝ) :
    Continuous (decrement f v t) := by unfold decrement; fun_prop

theorem inc_cont (hf : Continuous f) (x : Velocity) : Continuous (inc x f) := by
  unfold inc; fun_prop

theorem shifted_tent (hg : Continuous g) (hu : ∀ w, |g w| ≤ M)
    (hx : ‖x‖ ≤ h) (hh : h ≤ r) (hr : 0 < r) (v z : Velocity) :
    Third.mass*inc x g v - 4096*(h/r)*M*polynomialMass ≤
      ∫ w, tent (w-z) * decrement (inc x g) v r w := by
  let G (w : Velocity) := g (v + r • (w+z))
  have hG : Continuous G := by unfold G; fun_prop
  have hM := (abs_nonneg _).trans (hu 0)
  have hi : ‖r⁻¹ • x‖ ≤ h/r := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hx (inv_pos.mpr hr).le
  have hj := tent_difference (hi.trans ((div_le_one hr).mpr hh)) hG (fun w => hu _)
  have hI : Integrable (fun w => tent w * inc x g (v+r • (w+z))) := by
    have hc : Continuous (fun w => inc x g (v+r • (w+z))) :=
      (inc_cont hg _).comp (by fun_prop)
    simpa only [sub_zero] using tent_product hc 0
  have he (w : Velocity) : inc x g (v+r • (w+z)) = G (w+r⁻¹ • x)-G w := by
    unfold G inc
    rw [add_right_comm w (r⁻¹ • x) z,smul_add r (w+z),smul_inv_smul₀ hr.ne',← add_assoc]
  rw [← integral_add_right_eq_self (fun w => tent (w-z) * decrement (inc x g) v r w) z]
  simp only [add_sub_cancel_right,decrement,mul_sub]
  rw [integral_sub (tent_int.mul_const _) hI,integral_mul_const,Third.mass]
  apply sub_le_sub_left
  simp_rw [he]
  refine hj.trans ?_
  have hp := polynomialMass_nonneg
  gcongr

def penalty (f g : Velocity → ℝ) (v : Velocity) (s : ℝ) :=
  test f (decrement g v (tan (s/2))) v

theorem penalty_nonneg (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, g w ≤ g v) (s : ℝ) (X : Spin) :
    0 ≤ penalty f g v s X :=
  mul_nonneg (sub_nonneg.mpr (hg _)) (hf _)

theorem penalty_int (hf : Background f M) (hg : Continuous g) (hu : ∀ w, |g w| ≤ K)
    (hγ : VerySoft γ) (v : Velocity) (s : ℝ) : Integrable (penalty f g v s) (spinLaw γ) := by
  have hi : Continuous (penalty f g v s) := by
    have hh := hf.continuous
    unfold penalty test decrement spinTangent
    fun_prop
  refine ((hf.partner_int hγ v).const_mul (K+K)).mono' hi.aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_eq_abs,penalty,test,abs_mul,abs_of_nonneg (hf.nonneg _)]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (hu _) (hu _))) (hf.nonneg _)

open Continuation in
theorem penalty_lower (hf : Background f M) (ht : TwoGaussians f c C a A)
    (hg : Continuous g) (hu : ∀ w, |g w| ≤ K) (hm : ∀ w, inc x g w ≤ inc x g v)
    (hx : ‖x‖ ≤ h) (hh : 0 < h) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hδ : 2*h ≤ δ) (hband : δ ≤ s) :
    compactFloor c A * (Third.mass*inc x g v - 8192*(h/δ)*K*polynomialMass) ≤
      sweep*radius v^4 * ∫ X, penalty f (inc x g) v s X ∂spinLaw γ := by
  obtain ⟨z,hz⟩ := exists_point v
  have hp := compactFloor_pos ht.lower_pos A
  have hi (w) : |inc x g w| ≤ K+K := (abs_sub _ _).trans (add_le_add (hu _) (hu _))
  have hj := penalty_int hf (inc_cont hg x) hi hγ v s
  have h₀ : 0 < tan (s/2) := by linarith [tan_lower hs]
  have h₁ : h ≤ tan (s/2) := by linarith [tan_lower hs]
  refine le_trans ?_ (recoil_floor ht hf.nonneg (fun _ => sub_nonneg.mpr (hm _))
    (dec_cont (inc_cont hg x) v (tan (s/2))) hγ hz hj)
  refine mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_left ?_ _)
    (shifted_tent hg hu hx h₁ h₀ v z)) hp.le
  have hδ₀ : 0 < δ := by linarith
  have hr : h / tan (s/2) ≤ 2 * (h/δ) := by
    field_simp
    linarith [tan_lower hs]
  have hK := (abs_nonneg _).trans (hu 0)
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hK polynomialMass_nonneg)]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
