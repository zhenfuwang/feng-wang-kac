import FengWangKac.BoltzmannSpatialCenter

/-! # A gain of one inverse band scale in the translated average -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

def spread (M δ X K r : ℝ) :=
  (π*4/3*(12*X)^3)*(72/K*((π*4/3*r^3)*(M*(13*X*K*r)^δ)))

theorem offset (hr : 0 < r) (hK : 1 ≤ K) (hl : K*r/4 ≤ t) (hh : ‖h‖ ≤ r) :
    ‖t⁻¹ • h‖ ≤ 4/K := by
  have hk := zero_lt_one.trans_le hK
  have ht := (by positivity : 0 < K*r/4).trans_le hl
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_eq_div,
    div_le_div_iff₀ ht hk]
  exact (mul_le_mul_of_nonneg_right hh hk.le).trans (by linarith)

theorem translated (hf : Profile f M δ) (hr : 0 < r)
    (hX : 1+‖x‖ ≤ X) (hK : 1 ≤ K) (hh : ‖h‖ ≤ r) (ht : t ∈ Icc (K*r/4) (K*r))
    (e : Direction) :
    (∫ z, shadow x e z * sample (LocalMass.gap r h) f (x-t • z)) ≤ spread M δ X K r := by
  have hx : 1 ≤ X := le_trans (le_add_of_nonneg_right (norm_nonneg x)) hX
  have hk := zero_lt_one.trans_le hK
  have hm := hf.pos
  have ht' := (by positivity : 0 < K*r/4).trans_le ht.1
  let C := area r*f x
  let Y := 72/K*((π*4/3*r^3)*(M*(13*X*K*r)^δ))
  let j := t⁻¹ • h
  have hi := focus_int (shadow_int x e) hf.toDensity hr x t C
  have hj := (focus_int (shadow_int x e) hf.toDensity hr (x+h) t C).comp_add_right j
  have hu : IntegrableOn (fun _ => Y) (closedBall (0:Velocity) (12*X)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  rw [centered_gap (shadow_int _ _) hf.toDensity hr x h C]
  refine (integral_mono (hi.sub hj) (hu.integrable_indicator measurableSet_closedBall)
    fun z => ?_).trans_eq ?_
  · change focus _ _ _ _ _ _ z - focus _ _ _ _ _ _ (z+t⁻¹ • h) ≤ _
    rw [focus_sub ht']
    have hs := offset hr hK ht.1 hh
    by_cases hz : z ∈ closedBall (0:Velocity) (12*X)
    · rw [indicator_of_mem hz]
      rw [mem_closedBall,dist_zero_right] at hz
      have hp : ‖x-(x-t • z)‖+r ≤ 13*X*K*r := by
        rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg ht'.le]
        have he := mul_le_mul ht.2 hz (norm_nonneg _) (by positivity)
        have ha := le_mul_of_one_le_left (mul_pos hk hr).le hx
        linarith only [he,ha,le_mul_of_one_le_left hr.le hK]
      have he : |shadow x e z-shadow x e (z+t⁻¹ • h)| ≤ 72/K := by
        refine (shadow_lip _ _ _ _).trans ?_
        rw [norm_sub_rev,add_sub_cancel_left]
        exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by ring)
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul he (local_change hf hr hp) (abs_nonneg _) (by positivity)))
    rw [indicator_of_notMem hz]
    rw [mem_closedBall,dist_zero_right] at hz
    have hg : 8*(1+‖x‖) < ‖z+t⁻¹ • h‖ := by
      have h₁ : 4/K ≤ 4 := div_le_self (by norm_num) hK
      linarith [norm_sub_le_norm_add z (t⁻¹ • h)]
    rw [shadow_zero (by linarith : 8*(1+‖x‖) < ‖z‖),shadow_zero hg,sub_self,zero_mul]
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    volume_velocity_ball _ (by positivity : 0 ≤ 12*X)]
  rfl

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
