import FengWangKac.BoltzmannHSUUpper

/-! # Velocity sections of the hard-sphere flux at finite kinetic energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

variable {h : Event → ℝ}

def row (h : Event → ℝ) (p : Pair) := ∫ σ, h (p,σ) ∂surface
def kernel (h : Event → ℝ) (v : Velocity) := ∫ w, row h (v,w)

theorem row_int (hi : Integrable h events) : Integrable (row h) := hi.integral_prod_left

theorem kernel_int (hi : Integrable h events) : Integrable (kernel h) :=
  (row_int hi).integral_prod_left

theorem kernel_integral (hi : Integrable h events) :
    (∫ v, kernel h v) = ∫ e, h e ∂events := by
  rw [integral_prod _ hi,Measure.volume_eq_prod,integral_prod _ hi.integral_prod_left]
  rfl

theorem kernel_bound (hi : Integrable h events) :
    (∫ v, ‖kernel h v‖) ≤ ∫ e, ‖h e‖ ∂events := by
  rw [← kernel_integral hi.norm]
  have hr := row_int hi
  refine integral_mono_ae (kernel_int hi).norm (kernel_int hi.norm) ?_
  filter_upwards [hr.prod_right_ae, (row_int hi.norm).prod_right_ae] with v hv hv'
  refine (norm_integral_le_integral_norm _).trans (integral_mono hv.norm hv' fun w => ?_)
  exact norm_integral_le_integral_norm _

theorem kernel_test (hi : Integrable h events) (hm : Measurable f) (hf : ∀ v, ‖f v‖ ≤ K) :
    Integrable (fun e => f (before e).1 * h e) events ∧
    (∫ v, f v * kernel h v) = ∫ e, f (before e).1 * h e ∂events := by
  have ht : Integrable (fun e => f (before e).1 * h e) events :=
    hi.bdd_mul (hm.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
      ⟨K,fun _ => hf _⟩
  refine ⟨ht,?_⟩
  rw [← kernel_integral ht]
  simp only [kernel,row,before,integral_const_mul]

def flat (f g : Velocity → ℝ) (e : Event) := price f g (before e)

theorem Finite.flat_int (hf : Finite f) (hg : Finite g) : Integrable (flat f g) events :=
  (hf.price_int hg).comp_fst surface

theorem Finite.flat_eq (hf : Finite f) (hg : Finite g) :
    (∫ e, flat f g e ∂events) = 4*π * ∫ p, price f g p := by
  rw [integral_prod _ (hf.flat_int hg)]
  simp only [flat,before,integral_const,surface_mass,smul_eq_mul,integral_const_mul]

theorem flux_io (f : Velocity → ℝ) (e : Event) :
    flux f e = flat f f (reversal e) - flat f f e := by
  simp only [flux,flat,price,before_reverse]
  simp only [before,after,speed_outgoing,mul_sub]

theorem Finite.flux_int (hf : Finite f) : Integrable (flux f) events := by
  have hi := hf.flat_int hf
  have hj : Integrable (fun e => flat f f (reversal e)) events :=
    reversal_preserving.integrable_comp_of_integrable hi
  exact (hj.sub hi).congr (ae_of_all _ fun _ => (flux_io _ _).symm)

theorem q_kernel (f : Velocity → ℝ) (v : Velocity) :
    Q sphereRate f f v = (4*π)⁻¹ * kernel (flux f) v := by
  rw [Q_eq,kernel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [row,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [sphereRate,hardSphere_rate,flux,before,after,product,div_eq_mul_inv]
  ring

theorem Finite.q_int (hf : Finite f) : Integrable (Q sphereRate f f) := by
  simp_rw [funext (q_kernel f)]
  exact (kernel_int hf.flux_int).const_mul _

theorem Finite.flux_norm (hf : Finite f) :
    (∫ e, ‖flux f e‖ ∂events) ≤ 4*π * (2 * ∫ p, price f f p) := by
  have hi := hf.flat_int hf
  have hj : Integrable (fun e => flat f f (reversal e)) events :=
    reversal_preserving.integrable_comp_of_integrable hi
  have hk : (∫ e, flat f f (reversal e) ∂events) = ∫ e, flat f f e ∂events :=
    reversal_preserving.integral_comp' _
  refine (integral_mono hf.flux_int.norm (hj.add'' hi) ?_).trans_eq ?_
  · intro e
    dsimp only
    rw [flux_io]
    apply (norm_sub_le _ _).trans
    have hp (e : Event) : 0 ≤ flat f f e := hf.price_pos hf _
    rw [Real.norm_of_nonneg (hp _),Real.norm_of_nonneg (hp _)]
  rw [integral_add hj hi,hk,hf.flat_eq hf]
  ring

theorem Finite.q_norm (hf : Finite f) (hk : KineticBound f E) :
    (∫ v, ‖Q sphereRate f f v‖) ≤ 4*√E := by
  have h := (kernel_bound hf.flux_int).trans hf.flux_norm
  simp_rw [q_kernel,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (4*π)⁻¹),
    integral_const_mul]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4*π)⁻¹)).trans
  rw [inv_mul_cancel_left₀ (by positivity)]
  have h₁ := hf.integral_price hf
  rw [hk.mass] at h₁
  linarith only [h₁,show (∫ v, first f v) ≤ √E from hk.first_bound]

theorem Finite.q_test (hf : Finite f) (hm : Measurable g) (hg : ∀ v, ‖g v‖ ≤ K) :
    (∫ v, g v * Q sphereRate f f v) =
      (4*π)⁻¹ * ∫ e, g (before e).1 * flux f e ∂events := by
  rw [← (kernel_test hf.flux_int hm hg).2,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun v => by
    dsimp only
    rw [q_kernel,mul_left_comm])

end FengWangKac.Boltzmann.HSU
